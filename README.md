# q-HQC_test

C言語による誤り訂正符号の符号化・復号実験用リポジトリです。

AG符号、Reed–Solomon符号、Reed–Muller符号などを実装し、復号可能な誤り数、符号化率、復号時間、復元した誤りベクトルなどを調べることを目的としています。

> **注意:** このリポジトリは研究・動作実験用です。`q_hqc_template.c` はCAB型AG符号を組み込んだHQC風の鍵生成・暗号化・復号を一体化した試作ですが、標準HQCではなく、暗号学的安全性・128-bit安全性を主張するものではありません。乱数生成器も実験用であり、実運用の鍵や暗号化乱数には使用しないでください。

## 収録プログラム

| ファイル | 内容 |
|---|---|
| `cab_ag_error_recovery.c` | GF(2^12) 上の一重点AG符号。Kotter型の補間を用いる決定的な一意復号実験 |
| `cab_ag_list_decoder.c` | 同じAG符号に対するGuruswami–Sudan型リスト復号実験。補間と級数根探索を行う |
| `rs_gao_cli.c` | GF(2^m) 上の評価型Reed–Solomon符号とGao復号 |
| `rm.c` | RM(1,m) 符号を複数回反復した符号とFWHT復号 |
| `rm_cab_concat.c` | 反復RM(1,m)を外符号、GF(4096)上のCAB AGリスト復号符号を内符号とする連接符号実験 |
| `q_hqc_template.c` | GF(4096)上のCAB AG符号を組み込んだHQC風の公開鍵暗号・復号一体型実験 |
| `golay.c` | 二元Golay [23,12,7] 符号の系統符号化と、シンドローム表による最大3ビット誤り復号 |

## q-HQC風の公開鍵暗号実験

### `q_hqc_template.c`

GF(4096)上の一重点CAB型AG符号をメッセージ符号として使い、HQC風の公開鍵暗号化と秘密鍵復号を一つのプログラムで実行します。暗号方式そのものの安全性を評価するものではなく、符号化・誤差の発生・AGリスト復号が一連の流れでどう動くかを調べるための試作です。

鍵生成は次の式です。

$
s=x+hy
$

公開鍵は $(h,s)$、秘密鍵は $(x,y)$ です。暗号化は公開鍵だけを使い、

$
u=r_1+hr_2,\
v=C(m)+sr_2+e
$

を計算します。秘密鍵による復号側の処理は

$
t=v+uy=C(m)+xr_2+yr_1+e
$

となります。ここでは有限体の標数が2なので、減算と加算は同じXORです。残差誤差の上界として

$
t_{\rm bound}=w_xw_{r_2}+w_yw_{r_1}+w_e
$

を使い、CAB型AG符号のGuruswami–Sudanリスト復号でメッセージを回収します。

### ビルド

```sh
gcc -O2 -march=native -std=gnu11 -fopenmp -Wall -Wextra q_hqc_template.c -lm -o q_hqc_template
```

### 実行例

```sh
./q_hqc_template --seed 1 --N 150 --k 2 --wkey 3 --we 1
```

主なオプション：

| オプション | 意味 |
|---|---|
| `--N N` | 符号長（最大20160） |
| `--k K` | メッセージ次元 |
| `--wkey W` | $x,y,r_1,r_2$ の重みの共通値 |
| `--wx/--wy/--wr1/--wr2 W` | 各ベクトルの重みを個別指定 |
| `--we W` | 追加誤差 $e$ の重み |
| `--wh W` | 公開多項式 $h$ の重み。0なら一様な密ベクトル |
| `--s S --l L` | GS補間の多重度・$z$ 次数。0なら自動選択 |
| `--m0 A --m1 B` | メッセージ先頭2シンボルを指定 |
| `--trials T` | 独立試行回数 |
| `--dump-vectors` | 公開鍵・秘密鍵・暗号文・残差誤差を全座標表示 |
| `--check-curve` | 曲線の有理点数を全列挙して確認 |

プログラムは平文、公開鍵、秘密鍵、暗号文 $(u,v)$、残差誤差の重み、復号結果、PASS/FAIL、処理時間を表示します。既定では長いベクトルを省略表示し、`--dump-vectors` を付けると全座標を出力します。

暗号化関数は公開鍵のみを受け取ります。残差誤差 $E=xr_2+yr_1+e$ の表示は、実験用メイン関数が診断用に保持した一時乱数と秘密鍵から別途計算するもので、暗号文には含まれません。

## 1. AG符号：一意復号

### `cab_ag_error_recovery.c`

有限体 GF(2^12) 上の代数曲線

$$
y^{64}+y=x^5
$$

に対応する一重点AG符号を扱います。

- 有限体：GF(2^12)（原始多項式 `0x1053`）
- 曲線の種数：126
- アフィン有理点数：20224
- 符号：$C_L(D,mQ_\infty)$
- 次元 $k$ に対応する $m$ は Weierstrass 半群の重みから選択
- 復号：Kotter型の補間により $(\Lambda,N)$ を求め、$N/\Lambda$ を計算
- 出力：復号結果、元の誤りベクトル、復元した誤りベクトル

このプログラムは、受信シンボルと誤りのある位置を使って補間問題を構成し、得られた関数から符号語を復元します。誤り数が設計上の保証範囲内にある場合に、元の符号語を復元できるかを検証します。

### ビルド

```sh
cc -O2 -march=native -std=c11 -fopenmp cab_ag_error_recovery.c -o cab_ag_error_recovery
```

OpenMPを使わない場合は `-fopenmp` を外してください。

### 実行

```sh
./cab_ag_error_recovery [seed] [N] [k] [error_weight]
```

例：

```sh
./cab_ag_error_recovery 1 20000 2000 6000
```

| 引数 | 意味 |
|---|---|
| `seed` | 乱数シード |
| `N` | 符号長。アフィン有理点数以下 |
| `k` | 符号の次元。実装上は $1\le k\le N/2$ |
| `error_weight` | 注入するシンボル誤り数 |

実行結果には、符号のパラメータ、設計距離の下界、保証訂正数、処理時間、係数の一致判定などが表示されます。

`recovered_error.txt` には各座標について、次の形式で誤りベクトルが出力されます。

```text
index recovered_E original_E
```

ここで誤りは GF(2^12) のシンボル誤りです。二元符号のビット誤り数とは区別してください。

## 2. AG符号：リスト復号

### `cab_ag_list_decoder.c`

一意復号版と同じ曲線上のAG符号に対して、Guruswami–Sudan型のリスト復号を実装した実験プログラムです。

処理は大きく二段階です。

1. 受信点で所定の多重度を満たす補間多項式 $Q(x,y,z)$ を、Kotter型のモジュール更新で構成する。
2. Roth–Ruckenstein型の級数根探索で候補を求め、候補関数を構成して受信語との距離を検査する。

補間では $x\ne0$ の点を使用します。したがって、保証訂正数の計算も使用点数を基準にしています。最終候補は指定された全 $N$ 座標で距離を検査します。

### ビルド

```sh
cc -O2 -march=native -std=c11 -fopenmp cab_ag_list_decoder.c -o cab_ag_list_decoder
```

OpenMPなしでもビルドできます。x86環境ではAVX2が利用可能な場合にSIMD処理を有効にします。環境変数 `NO_SIMD` を設定するとSIMDを無効にできます。

```sh
NO_SIMD=1 ./cab_ag_list_decoder 1 20000 2000 10000
```

### 実行

```sh
./cab_ag_list_decoder [seed] [N] [k] [error_weight] [s] [l] [radius]
```

例：

```sh
./cab_ag_list_decoder 1 20000 2000 10000
```

| 引数 | 意味 |
|---|---|
| `seed` | 乱数シード |
| `N` | 符号長 |
| `k` | 符号の次元。実装上は $1\le k\le N/2$ |
| `error_weight` | 注入するシンボル誤り数 |
| `s` | 補間多重度。0なら自動選択 |
| `l` | $z$ の次数上限。0なら自動選択 |
| `radius` | リストに残す候補の最大距離。省略時は `error_weight` |

`s=0` または `l=0` の場合、指定されていないパラメータを含めて探索し、目標半径に到達する候補のうち推定コストが小さい組を選びます。自動選択で目標に届く組がない場合は、探索範囲内で最大半径を与える組を選びます。

### パラメータ計画モード

符号の次元を固定して保証誤り数を調べる：

```sh
./cab_ag_list_decoder --opt-t N k
```

誤り数を固定して、一意復号とリスト復号で可能な最大次元を比較する：

```sh
./cab_ag_list_decoder --opt-k N error_weight
```

この計画モードの結果は、実装内の補間次数・多重度の探索範囲に基づく見積もりです。実際の復号成功や実行時間を保証するものではありません。

候補の一覧、送信符号語がリストに含まれるかどうか、最近傍候補の誤りベクトルが表示されます。最近傍候補の誤りベクトルは `recovered_error.txt` にも保存されます。

## 3. Reed–Solomon符号：Gao復号

### `rs_gao_cli.c`

GF(2^m) 上の評価型Reed–Solomon符号とGao復号を実装しています。

符号語は次数 $k$ 未満の多項式 $f(X)$ を評価点に代入して生成します。

$$
(f(0),f(1),\ldots,f(N-1))
$$

復号では補間多項式と評価点多項式を構成し、拡張ユークリッド互除法によってメッセージ多項式を復元します。

### ビルド

```sh
cc -O3 -march=native -std=c11 -Wall -Wextra rs_gao_cli.c -o rs_gao
```

### 実行

```sh
./rs_gao [options]
```

例：

```sh
./rs_gao --m 15 --poly 0x8003 --len 20000 --k 1000 --errors 5000 --seed 1
```

| オプション | 意味 | デフォルト |
|---|---|---:|
| `--m M` | GF(2^M) の拡大次数（2～15） | 15 |
| `--poly P` | 原始多項式。$x^M$ の項を含む完全な表記 | Mに応じて自動選択 |
| `--len N` | RS符号長。$2\le N\le 2^M$ | 20000 |
| `--k K` | メッセージ多項式の係数数・符号次元 | 1000 |
| `--errors E` | 注入するシンボル誤り数 | 5000 |
| `--seed S` | 乱数シード | 1 |
| `--help` | ヘルプ表示 | - |

自動選択される原始多項式は、$M=6,8,12,15$ の場合です。それ以外の拡大次数では `--poly` を指定してください。指定する多項式が、その有限体の原始多項式として有効であることをプログラムが確認します。

Gao復号は一意復号であり、実行時の誤り数は

$$
E\le\left\lfloor\frac{N-K}{2}\right\rfloor
$$

である必要があります。

## 4. Reed–Muller符号：反復符号とFWHT復号

### `rm.c`

一次Reed–Muller符号 $RM(1,m)$ を生成し、同じ符号語を複数回反復した符号を扱います。

基本符号のパラメータは次のとおりです。

$$
N_0=2^m,\qquad K=m+1,\qquad d=2^{m-1}
$$

符号化ではアフィンBoolean関数を使い、復号では反復位置を合成した後に高速Walsh–Hadamard変換（FWHT）を実行します。最大相関を持つ候補から情報語を決定します。

### ビルド

```sh
cc -O3 -march=native -Wall -Wextra rm.c -o rm
```

### 実行

```sh
./rm m multiplicity errors [seed]
```

例：

```sh
./rm 10 3 1000 1
```

| 引数 | 意味 |
|---|---|
| `m` | RM(1,m) の次数パラメータ（1～20） |
| `multiplicity` | 同じ符号語を反復する回数 |
| `errors` | 反転させる異なる座標の数 |
| `seed` | 乱数シード（省略可） |

全体の符号長は $N=2^m\times\text{multiplicity}$、情報次元は $K=m+1$ です。出力には情報語、復号結果、相関メトリック、PASS/FAILが表示されます。

このプログラムの誤りは、各座標の符号記号 $+1/-1$ を反転する二元誤りです。RS符号やAG符号のシンボル誤りとはモデルが異なります。


## 5. 連接符号：反復RM + CAB AGリスト復号

### `rm_cab_concat.c`

外符号に反復RM(1,m)、内符号にGF(4096)上のCAB AG符号を使う連接構成です。

1. RM(1,m)の符号語を `multiplicity` 回反復する。
2. ビット列を12ビットずつGF(4096)シンボルに詰める。最後のシンボルに余りがあれば上位側を0で埋める。
3. そのシンボル列をAG符号の情報係数として符号化する。
4. 内側AG符号語にGF(4096)シンボル誤りを加え、CABのGuruswami–Sudan型リスト復号を実行する。
5. 各リスト候補を12ビット列に戻し、外側RMのFWHT復号でメッセージを判定する。

### ビルド

```sh
cc -O2 -march=native -std=c11 -fopenmp rm_cab_concat.c -o rm_cab_concat
```

OpenMPを使わない場合は `-fopenmp` を外してください。AVX2対応CPUでは実行時にSIMDを選択します。無効化する場合：

```sh
NO_SIMD=1 ./rm_cab_concat 10 3 20000 1000 1
```

### 実行

```sh
./rm_cab_concat rm_m multiplicity N_AG symbol_errors [seed] [s] [l] [radius]
```

例：

```sh
./rm_cab_concat 10 3 20000 1000 1
```

| 引数 | 意味 |
|---|---|
| `rm_m` | 外符号RM(1,m)のパラメータ（1～20） |
| `multiplicity` | RM符号語の反復回数 |
| `N_AG` | 内側AG符号の符号長（最大20224） |
| `symbol_errors` | 内側AG符号語に加えるGF(4096)シンボル誤り数 |
| `seed` | 乱数シード |
| `s`, `l` | AGリスト復号の補間多重度・z次数。0なら自動選択 |
| `radius` | AGリストに残す最大距離。省略時は `symbol_errors` |

内側AG符号の次元は
`ceil(2^rm_m * multiplicity / 12)`
として自動決定します。実装上の条件は `k_AG <= N_AG/2` です。表示される実効二元符号化率は
`(rm_m+1)/(12*N_AG)`
です。

**誤り数の単位に注意してください。** `symbol_errors` はGF(4096)シンボル誤りであり、RM側のビット誤り数ではありません。リスト復号候補が得られなければ外符号復号も実行できません。候補が得られた場合は、候補ごとにRM復号結果・外符号整合性・元メッセージとの一致を表示します。

## 6. 二元Golay符号 [23,12,7]

### `golay.c`

生成多項式

$$
g(x)=x^{11}+x^9+x^7+x^6+x^5+x+1
$$

を使う二元巡回Golay符号です。12ビットの情報語を23ビットの符号語に系統符号化し、シンドローム表で最大3ビット誤りを訂正します。

復号表は重み0、1、2、3の誤りパターンを全列挙して構築します。Golay [23,12,7] は完全符号なので、これらの2048パターンが2048個のシンドロームをちょうど一度ずつ覆います。

### ビルド

```sh
cc -O2 -std=c11 -Wall -Wextra -Wpedantic golay.c -o golay
```

### 実行

```sh
./golay [message [error_mask]]
```

例：

```sh
./golay 0xA53 0x0008082
```

- `message`：12ビット整数（0～4095）
- `error_mask`：23ビットの誤りパターン。1のビット位置が反転します。
- 引数を省略すると、組み込みのデモデータを使います。

出力には符号語、受信語、シンドローム、推定誤り、訂正後の符号語、復号メッセージと照合結果が表示されます。

**訂正保証は誤り重み3以下です。** 4ビット以上の誤りでは、シンドローム復号器が別の符号語へ誤訂正する可能性があります。したがって、4ビット以上の入力で偶然PASSになっても、訂正保証を意味しません。

## 実験結果の読み方と注意

- **符号化率** $R=K/N$ は、情報次元と符号長から計算します。
- **誤り数**は符号ごとに単位が異なります。AG/RSでは有限体シンボル、RMでは二元座標の反転です。
- **一意復号保証**と**リスト復号保証**は区別してください。保証範囲外で復号に成功しても、それだけで一般的な訂正保証が得られたことにはなりません。
- **実測成功**は指定した乱数シード・パラメータでの実験結果です。一般の誤りパターンに対する保証や、暗号学的安全性の証明ではありません。
- 実行時間の比較では、同じ符号長・次元・誤りモデル・ハードウェア・コンパイルオプションをそろえてください。
- これらのプログラムの乱数生成器は実験用です。暗号用途の秘密鍵や暗号化乱数を生成するためのCSPRNGとして使用しないでください。

## ライセンス

本リポジトリは GNU General Public License v3.0（GPL-3.0）で公開されています。詳細は [LICENSE](LICENSE) を参照してください。


## Prime-field branch: RS/Gao prototype

The `HQC_Prime` branch adds `rs_gao_prime.c`, a first standalone implementation of evaluation Reed–Solomon coding and Gao decoding over a prime field \\(\\mathbb F_p\\).

```sh
cc -O3 -std=c11 -Wall -Wextra -Wpedantic rs_gao_prime.c -o rs_gao_prime
./rs_gao_prime --p 10007 --len 1000 --k 200 --errors 400 --seed 1
```

Options:

| Option | Meaning |
|---|---|
| `--p P` | Prime field order (2 to 65521) |
| `--len N` | RS evaluation length; must satisfy `N <= P` |
| `--k K` | Message polynomial degree is less than K |
| `--errors E` | Number of changed RS symbols |
| `--seed S` | Reproducible experimental seed |

Evaluation points are \\(0,1,\\ldots,N-1\\). The implementation validates primality and the distinct-point condition. Gao decoding is unique decoding, with guaranteed radius \\(\\lfloor(N-K)/2\\rfloor\\); it is not a list decoder.

This file is the prime-field RS/Gao component, not yet the complete RS + repeated-RM concatenated construction. The next integration step is to encode the repeated binary RM(1,m) word, pack its bits into base-\\(2^b\\) symbols with \\(2^b\\le p\\), apply the prime-field RS encoder, then reverse those stages after Gao decoding. The padding rule and all effective lengths must be printed so the rate comparison is unambiguous.

As with the other programs in this repository, this is a reproducible coding-theory experiment, not a cryptographic security claim. Its xorshift generator is for test data only.

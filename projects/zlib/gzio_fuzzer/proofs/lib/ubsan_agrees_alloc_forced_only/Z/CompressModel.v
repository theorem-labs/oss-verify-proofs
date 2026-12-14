(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/CompressModel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Export TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_CompressModel () := KReplay.lz_vm "##?dI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00C!t4k6ZIface3arrI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqb!sC=add!sC<4landC!vNx;sym_buf_getK!uN?2!sD=8positive01!sKG3!u^<6shiftl!skG2!t{@1!wi,4Init9Datatypes4bool00!sF25Logic2eq!s@4!s`-prod00K!sFA1!wml5Trees9send_bits!{0s7arr_getC!uG<negb!z4y=extra_dbits_a!t2y6d_code!}$=su!uT~ra_l!uT~e=length!uY$!t2{8LITERALS!u9zbase_!u>&a!{Es6wrap32!#64y!u1$dist!u/n9SendModel7sbs_run!#4:<list!#4:>!sF$2!sFB1!~Y<3appK!#5y:!#59rBcompress_block_sym!t0l=C!t&&!vv$9sym_calls".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition sym_d0 (s : deflate_state) (sx : Z) : Z := Z.land (sym_buf_get s sx) 255.
Definition sym_d1 (s : deflate_state) (sx : Z) : Z := Z.land (sym_buf_get s (sx + 1)) 255.
Definition sym_lc (s : deflate_state) (sx : Z) : Z := sym_buf_get s (sx + 1 + 1).
Definition sym_dist (s : deflate_state) (sx : Z) : Z := sym_d0 s sx + Z.shiftl (sym_d1 s sx) 8.

Definition sym_calls (s : deflate_state) (lfc ldl dfc ddl : arr) (sx : Z) : list (Z * Z) :=
  let dist := sym_dist s sx in
  let lc := sym_lc s sx in
  if dist =? 0 then [(arr_get lfc lc, arr_get ldl lc)]
  else
    let code := arr_get length_code_a lc in
    let extra := arr_get extra_lbits_a code in
    let dist' := dist - 1 in
    let dcode := d_code dist' in
    let dextra := arr_get extra_dbits_a dcode in
    [(arr_get lfc (code + LITERALS + 1), arr_get ldl (code + LITERALS + 1))]
    ++ (if negb (extra =? 0) then [(lc - arr_get base_length_a code, extra)] else [])
    ++ [(arr_get dfc dcode, arr_get ddl dcode)]
    ++ (if negb (dextra =? 0) then [(wrap32 (dist' - arr_get base_dist_a dcode), dextra)] else []).

Lemma compress_block_sym_eq : forall s lfc ldl dfc ddl sx,
  compress_block_sym s lfc ldl dfc ddl sx = (sbs_run s (sym_calls s lfc ldl dfc ddl sx), sx + 1 + 1 + 1).
Proof.
  ltac2:(KReplay.run1z (kr_t_CompressModel ()) [] "##SYp%1p%2p'2g0000S10g001VS11Q!s%'g002jS12g003HS13g003eS14g004BS15g004`S16f5f0O2g006BS17g006`S18Q!s%4g007ES19O1!s$1S1:!se$7jS1;Q15Q16f5Q14f0Q17Q!sV$2S1<O2Q1:O2Q!t1$8JS1=Q!s%&!sx+S1>O2O2S1?g008oS1@O2S1Ag009MS1BQ1Bg009mS1Cg00:GS1DQ10Q1!sY$EQ1BQ1Ef0g00:gS1F!sA%g00;GS1Gf7g00<`S1HQ12f6Q16f7Q14Q14f2!tu/I!s3/JO2S1KO3S1LQ!s_%5Q!s6%MO3!sd$J!sU/NO4Q!tF'!t\$0g00>8S1OQ13!sg%g00>VS1Pg00@:S1Qg00AWS1R!ss$!vX$7f2!vH+!vl'7Q1I!s;+!vA$!tE/SO1S1TO3S1UQ1@O2O1S1VQ1G!s%$B!t]$!tO0B4S1W!s4+CXS1X!uL&YO3S1Z!sk+[!sk%f7Q!vT+4!s%$Yg00E<S1\!tW1]O3S1^!vH,!s6$_O3S1`Q1RQ1K!tC+F[S1aQ1YO3O2S1bQ1ZO3Q1`n010!s#$20100!so&4Q!uS%c!s6&3!s6&dO3S1eg00H?S1f!t/$S!t/+IVS1g!sO$!uA%hQ1UO3Q1e!t101Q1NO4!s9-001Q!yP-K8S1if7!z6%LSQ1D!xH$!z-$jO1S1k!z,$M3S1lQ1j!sa$2!s%$LQ1MO4g00MSQ!sQ%mO3g00N3S1n!sQ$!sW2^Q1_O4Q1mO3Q!sH&BQ1kQ1[!sQ4!vM$!sQ'm!vR3!t+8cQ1d!sY+!s~%V!sK4!vB$!s~:O3O3O3!vH1O2!v]$O3!u{$NPS1oQ1E!{h-if6!t34!y2'6!yd'f1!yY,!yc/pO2S1qO3!xt,qO3!tm&O2!sb$p!sV,O4O2!{M/Q!{H'Q1X!s`%3!{=&!uv$BQ1C!tz1!|63Q1PQ1QQ!}P/8f3!}P48Q14f3!u-/r!}_=sO1S1tO3S1u!|r+v!}_/f0!}$&8!ul&!#4Q%!uA-!tA%Q1r!t#/wO2S1xO3S1yQ!}K3zO3S1{!}x,!s6$|O3S1}!uT$x!t''aQ1y!}F%~!vb-yO3S20O3Q1}!}T85Q!uH$21!wn,!s6$2O3S23Q!}O&s!sx'g!sE$!uq$24Q1uO3Q23!}J34Q1w!u9-25!#6V/if8!{L:{Q1|!y8&S26!|U/f0!sS4~Q20!sS+7!|WJ21Q22!s\+8!|Z'v!sN4!uR$!sN'9!|]:O2Q25!|O%!}F$!zW<!y-'!y4&9!w2&8!y469!|d&4!v_/:!s3/;O2S2<O3S2=!yC32>O3S2?!z;+!s6%@O3S2AQ1RQ2<!yC,2=!yC$2B!yC,2=O3S2C!}j+6!|P39f4!|P49Q2:!|A<2DO1S2EO3S2F!z/+!s6%GO3S2H!yw&2D!yw,2E!yw'I!s;'P!sZ&JO3Q2H!z,52;!tB/K!z,29!xz:?Q2@!xR+L!sK:BQ2C!#7~1!sH2FQ2G!#7B/!zk52IQ2J!#7A<S2M!ye'K!ye'!#713!|C'!|#+27!s/'8Q29O3S2N!zS/2!sjS!u~%O!sj0i201bn0112001!w6%pB212!{VK2A!v>&3S2P!u}&3Q2P!x12!wy<!w],mQ!vCX1mQ!v5V1mQ!v#2!uz7!s:K!vA'B!s+$A!tI-Gf5!#6u+!#HC$Q1<!{2/QO2S2RO3S2!#AR%f3Q!s6%T!#F@$2Q!sU/UO!#F@2!#;Z9?!s\/VO1S2WO3S2X!#:v&2Y!#EW:!#=0/!tY%ZO3S2[!sa+\!#5=%!uR-!s%$2Z!#4^3]O3S2^!uP,!s6$_O3S2`!~u$R!#4^,Z!#4^$aQ2[O3Q2!#EC82Q!u?%b!s6&1!s6&cO3S2d!#3t&V!#3t,W!#3t&eQ2XO3Q2d!z[3U!#E9;Q1if5!#9;&A!~T4SQ2T!#3B@^Q2!#Dd72\!sQ4!un$!#DdO2bQ2c!#4H/Q2Y!sK4!um$!#DdP2UO4O3e!{>%g00Njf5f4f3f2f1f0O6!v>1g00PL!sG1!sj,i212sxpB0121i223ddl!s3$2i233dfc!s3$3i243l!s@&4i253l!s@&5i261s!s1$6o").
Qed.

Lemma cb_loop_S : forall f s lfc ldl dfc ddl sx,
  compress_block_loop (S f) s lfc ldl dfc ddl sx =
    let s' := sbs_run s (sym_calls s lfc ldl dfc ddl sx) in
    let sx' := sx + 1 + 1 + 1 in
    if sx' <? ds_sym_next s' then compress_block_loop f s' lfc ldl dfc ddl sx' else s'.
Proof. intros. cbn [compress_block_loop]. rewrite compress_block_sym_eq. reflexivity. Qed.

Lemma cb_loop_0 : forall s lfc ldl dfc ddl sx, compress_block_loop 0 s lfc ldl dfc ddl sx = s.
Proof. reflexivity. Qed.

Lemma sbs_sym_next : forall cs s, ds_sym_next (sbs_run s cs) = ds_sym_next s.
Proof.
  induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH.
  rewrite send_bits_shape. reflexivity.
Qed.
Lemma sbs_lit_bufsize : forall cs s, ds_lit_bufsize (sbs_run s cs) = ds_lit_bufsize s.
Proof.
  induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH.
  rewrite send_bits_shape. reflexivity.
Qed.

Definition PBB (s : deflate_state) : Prop :=
  forall i, 0 <= i < arr_len (ds_pending_buf s) -> 0 <= arr_get (ds_pending_buf s) i < 256.

Definition sym_ok (PBL : Z) (s : deflate_state) (lfc ldl dfc ddl : arr) (sx : Z) : Prop :=
  0 <= sx /\ ds_lit_bufsize s + sx + 1 + 1 + 1 <= PBL
  /\ (sym_dist s sx <> 0 -> sym_dist s sx - 1 < 32768)
  /\ sbs_ok PBL s (sym_calls s lfc ldl dfc ddl sx).

Fixpoint cb_ok (PBL : Z) (fuel : nat) (s : deflate_state) (lfc ldl dfc ddl : arr) (sx : Z) : Prop :=
  match fuel with
  | O => True
  | S f =>
      sym_ok PBL s lfc ldl dfc ddl sx
      /\ (let s' := sbs_run s (sym_calls s lfc ldl dfc ddl sx) in
          let sx' := sx + 1 + 1 + 1 in
          if sx' <? ds_sym_next s' then cb_ok PBL f s' lfc ldl dfc ddl sx' else True)
  end.

Definition compress_block_ok (PBL : Z) (s : deflate_state) (lfc ldl dfc ddl : arr) : Prop :=
  BINV PBL s /\ PBB s
  /\ (ds_sym_next s <> 0 -> cb_ok PBL (Z.to_nat (ds_sym_next s)) s lfc ldl dfc ddl 0)
  /\ (let s1 := if negb (ds_sym_next s =? 0)
                then compress_block_loop (Z.to_nat (ds_sym_next s)) s lfc ldl dfc ddl 0 else s in
      sbs_ok PBL s1 [(arr_get lfc END_BLOCK, arr_get ldl END_BLOCK)]).

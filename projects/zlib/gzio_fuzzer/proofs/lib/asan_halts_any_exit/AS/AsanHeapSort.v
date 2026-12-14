(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AsanHeapSort.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 17 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import PropExec CatExec CatSim SeqExec StoreOk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AxSymExec3Sound.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Export AsanHeapSortDef.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import LiaFastAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_AsanHeapSort () := KReplay.lz_vm "#$^SI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2AS?AsanHeapSortDef2zi00!t@,4Init5Logic2eq!s@49Datatypes6option00C!t^q6zfetchK!tFC1C!sH;4andbC56Stdlib6ZArith6BinInt1Z3lebK!w#?1!sa=su!s~>eq!sC=6modulo!tF@2!sD=8positive!sKI3!w{<4bool00K!x];1C4ELinuxProcessSemantics5Riscv7Prelude4tget!uc=to_pos!vH=add!sC=div!yhr2ZT!ydD2!{h:x!{h>3nat!|I:3and00!z`25Peano2lt!uVr4HS_N!vo=mul!wq=of_na!t_ttozi!us,5Lists7ListDef3nthI!y|@5Instr5instr!#3es7HS_CODEK!tQM@K!|]A!#48<9andb_prop!wH<2le!wd=leb_!sF?eqb_eqC!z@76eq_indI!~-Jree!w1t4mkzt!xu<mapK!tkN1!tkr5ZT_eq!vy+5!vx$8!}X$Nat3Nat3le!#7w,P!wA+Pos3Pos6to!|I$!sh@tb!wc2!s=$add!yI<6lengthC4!s}'!vT$4List9nth_error!s{7sub!vAb<!vA/8mkzt_!#85>7div_pos!ty+9micromega9SatDivModCZ_mod_nonneg!s,&!sxAmod!{783no!tZ==mod_pos_bound!#7X;:comparison!#;K3!sL92!}o>t!#<574Tru!zme9LiaFastAS9zify_done!#45<list01I!wO5:ZM!s1';!u6%!tY$!#:s=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKi!y?>4uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp24!sIE2K!v=A1!v|<8B!uJ&C!zQ@CZ!sT$Checker_sound!sXA=!sX0C!ya<4find!vJI5!#FF?nat!u|<3nat02!#4[78!#<l$_!tq7;ZifyClasses;rew_iff_rev!t6A!#K\=max!t5B5mkrel!tx87iff_sym!t,34Znat5Nat2Z7inj_iff!t3B6mkapp2!#;W?!#Ip5!t73add!uDEapp!sK68ZifyInst@!#FU$_!x/%!#=~-!tC58inj_succ!w#<8max_spec!#JB8or!#3n7!#;J/div!#;J0!}4E3!z}I1!uQ9Z2Nat!vn+!uP95Z2Pos2id!siC!#={-!#?v,:!#@9$_map!#?`n>!#Hp%_!#A@%!yf>6ltb_l!#Bb@!#Tb5!xl-;!xl%b_!|SE7!}b&!#Z<<!#T0+!y#,!tA/>!sF'!zT$Z!te,!#E33!~2$!sE=7max_1_!#O>:5Pos!|\&max!#Vs?3!ukB3inj!|x?9I!y6%_Z!sL?7Inj_Z!uh/!wO46inj!x9/!sH59is!|K+!#@K?!#?g6!#A?:2!|tD5Psatz06!sOK!sxL!#<p>3Pol!#>'7!u>;1!tDK5!sOK7!sO6!#@k27!#\|F!#@eE5!t:F6!sJF!snG3!#7l75False!#^X;x01!s@83and!#7%?2i!#OQ<:!#\j$_map!#6]6=!#OU'!sH;>!sH,nth'!#=v8f_equal!#Fi<prod00!#;D;3oppC5!xU+!xM&6PosDef3Pos!#`]?7pos_subK!tMA!#@l<<pos_div_eucl!tV@!#C5'!#ZwK8!sRHaluop01K45stdpp9bitvector;definitions2bv!y9/!#6h3N02!tgN5!sRG;branch_cond!sXI!t+&3!t+T1!t+N9!vsN3!s~N:!sRN6!sRHmsize!tRJ!t~%7!vXT!tXO4!uXN!tXU!z>O4K!#sjt?!#mqH6bv_eqbC!||@4BvWf!trv=!tEA9bv_signed!tJv>!#o\rrkI!y:S0!uNv;!szv<!szv9!szv:I!~\M!wBw5!szv6!szv7!szv8I!#7~L!wBw1!szv2!#4N@;bv_un!#4P{3!szv4!#vZA2!#VXn:tget_empty!#I{7!#l%$0!#Gn79False!#vQ$!#D7B!$0qr3zst00!#<-H5bvmap!sR;?!s<2>!sb$!sE+:fetch_word!z$A7Z_to_bv!t6Z8is_ecall!uJBDecodeC:d!s-$_any!x}o6dst_ok!#Lh<pow!#ylrzexecK!y5v1!v8o4RREGC:!swm3Sim4TREL!s{s5npc_!wlc8PropExec6v_addi!xcr3w64!vktSIMC!xao;imm13_range!$#-o!vq%_w!|u<>pow_pos!#~\B:pow!#j\K7!sIE6!yLk4btgt!vRo9w64!wPh!#<`4g!uklgetrI!#8MX>machine_result00!snZ=!sn'state!#;h<!smB4step!v6lmks!x{p5hs_fxK!w0i!$5\r4z_pc!szr6z_regs!#<hs_tbl!#;koKEPT!#4\;8eqb!#y'6!#F_+7reflect!$;~c!z:+;step_beq_tk!{6lc_eq!vUo6c_eq!#=Ic!#6-0kept_refl!vhuf!$:_=eqb_n!v<d!tC3ne_ft!szutk!#aiS!#gOT4!#Gs<lt!$R=<8lt!|;B8BoolSpec!|<m<!v9%ltu!|=n5c_ltu!u_<!$$?&!{cn7!t@$!#G&l!v5-!{b>!u?$!#@-c!tC3geu!{bn!s{-tk".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.

Import ListNotations.
Local Instance hs_fx : PropExec.FPState := PropExec.fx0.
Open Scope Z_scope.

Lemma HS_CODE_length : length HS_CODE = HS_N. Proof. reflexivity. Qed.

Lemma hs_decode_all : map decode_any HS_WORDS = map (fun i => Some (i, 4)) HS_CODE.
Proof. apply (@bool_decide_eq_true_1 _ _). vm_cast_no_check (@eq_refl bool true). Qed.
Lemma hs_ecall_all : map is_ecall HS_WORDS = repeat false HS_N.
Proof. vm_compute. reflexivity. Qed.

Lemma hs_decode : forall k, (k < HS_N)%nat ->
  decode_any (nth k HS_WORDS (Z_to_bv 32 0)) = Some (nth k HS_CODE Ecall, 4).
Proof.
  intros k Hk.
  rewrite <- (map_nth decode_any HS_WORDS (Z_to_bv 32 0) k).
  rewrite (nth_indep (map decode_any HS_WORDS) (decode_any (Z_to_bv 32 0)) None) by (rewrite length_map; exact Hk).
  rewrite hs_decode_all.
  rewrite (nth_indep _ None (Some (Ecall, 4))) by (rewrite length_map; exact Hk).
  rewrite (map_nth (fun i => Some (i, 4)) HS_CODE Ecall k). reflexivity.
Qed.

Lemma hs_no_ecall : forall k, (k < HS_N)%nat -> is_ecall (nth k HS_WORDS (Z_to_bv 32 0)) = false.
Proof.
  intros k Hk.
  rewrite <- (map_nth is_ecall HS_WORDS (Z_to_bv 32 0) k).
  rewrite (nth_indep (map is_ecall HS_WORDS) (is_ecall (Z_to_bv 32 0)) true) by (rewrite length_map; exact Hk).
  rewrite hs_ecall_all. apply nth_repeat_lt. exact Hk.
Qed.

Lemma hs_two64_eq : hs_two64 = 2 ^ 64. Proof. reflexivity. Qed.
Lemma hs_m32_eq : hs_m32 = 2 ^ 32. Proof. reflexivity. Qed.

Lemma hs_u64 : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z Hz. rewrite AX2S.u_lit64a. apply Z.mod_small. lia. Qed.

Lemma bv64_mod_eq : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 -> Z_to_bv 64 a = Z_to_bv 64 b.
Proof. intros a b H. apply bv_eq. rewrite !AX2S.u_lit64a. exact H. Qed.

Lemma w64_mod : forall z, - 2 ^ 64 <= z < 2 ^ 65 -> w64 z = z mod 2 ^ 64.
Proof.
  intros z Hz. unfold w64. rewrite hs_two64_eq.
  destruct (Z.ltb_spec z 0) as [H0|H0].
  - apply (Z.mod_unique z (2 ^ 64) (-1)); lia.
  - destruct (Z.leb_spec (2 ^ 64) z) as [H1|H1].
    + apply (Z.mod_unique z (2 ^ 64) 1); lia.
    + symmetry. apply Z.mod_small. lia.
Qed.

Lemma w64_range : forall z, - 2 ^ 64 <= z < 2 ^ 65 -> 0 <= w64 z < 2 ^ 64.
Proof. intros z Hz. rewrite w64_mod by exact Hz. apply Z.mod_pos_bound. lia. Qed.

Lemma w64_bv : forall z, - 2 ^ 64 <= z < 2 ^ 65 -> Z_to_bv 64 (w64 z) = Z_to_bv 64 z.
Proof. intros z Hz. apply bv64_mod_eq. rewrite w64_mod by exact Hz. apply Z.mod_mod. lia. Qed.

Lemma imm12_range : forall imm : bv 12, - 2048 <= bv_signed imm < 2048.
Proof. intros imm. pose proof (bv_signed_in_range 12 imm ltac:(lia)) as H. unfold bv_half_modulus, bv_modulus in H. cbn in H. lia. Qed.
Lemma imm13_range : forall imm : bv 13, - 4096 <= bv_signed imm < 4096.
Proof. intros imm. pose proof (bv_signed_in_range 13 imm ltac:(lia)) as H. unfold bv_half_modulus, bv_modulus in H. cbn in H. lia. Qed.
Lemma imm21_range : forall imm : bv 21, - 2 ^ 20 <= bv_signed imm < 2 ^ 20.
Proof. intros imm. pose proof (bv_signed_in_range 21 imm ltac:(lia)) as H. unfold bv_half_modulus, bv_modulus in H. cbn in H. lia. Qed.
Lemma sh6_range : forall sh : bv 6, 0 <= bv_unsigned sh < 64.
Proof. intros sh. pose proof (bv_unsigned_in_range 6 sh) as H. unfold bv_modulus in H. cbn in H. lia. Qed.

Lemma v_addi_w : forall x imm, 0 <= x < 2 ^ 64 -> - 2 ^ 20 <= imm < 2 ^ 20 ->
  v_addi (Z_to_bv 64 x) imm = Z_to_bv 64 (w64 (x + imm)).
Proof. intros x imm Hx Hi. unfold v_addi. rewrite hs_u64 by lia. rewrite w64_bv by lia. reflexivity. Qed.

Lemma v_add_w : forall x y, 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 ->
  v_add (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (w64 (x + y)).
Proof. intros x y Hx Hy. unfold v_add. rewrite !hs_u64 by lia. rewrite w64_bv by lia. reflexivity. Qed.

Lemma land_ones64 : forall z, Z.land z (hs_two64 - 1) = z mod 2 ^ 64.
Proof. intros z. change (hs_two64 - 1) with (Z.ones 64). apply Z.land_ones. lia. Qed.

Lemma v_slli_w : forall x sh, 0 <= x < 2 ^ 64 -> 0 <= sh ->
  v_slli (Z_to_bv 64 x) sh = Z_to_bv 64 (Z.land (Z.shiftl x sh) (hs_two64 - 1)).
Proof. intros x sh Hx Hs. unfold v_slli. rewrite hs_u64 by lia. apply bv64_mod_eq. rewrite land_ones64. rewrite Z.mod_mod by lia. reflexivity. Qed.

Lemma slli_range : forall x sh, 0 <= Z.land (Z.shiftl x sh) (hs_two64 - 1) < 2 ^ 64.
Proof. intros x sh. rewrite land_ones64. apply Z.mod_pos_bound. lia. Qed.

Lemma v_srli_w : forall x sh, 0 <= x < 2 ^ 64 -> v_srli (Z_to_bv 64 x) sh = Z_to_bv 64 (Z.shiftr x sh).
Proof. intros x sh Hx. unfold v_srli. rewrite hs_u64 by lia. reflexivity. Qed.

Lemma srli_range : forall x sh, 0 <= x < 2 ^ 64 -> 0 <= sh -> 0 <= Z.shiftr x sh < 2 ^ 64.
Proof.
  intros x sh Hx Hs. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]|].
  apply (Z.le_lt_trans _ x); [|lia]. apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|].
  assert (1 <= 2 ^ sh) by (apply Z.pow_le_mono_r with (a := 2) (b := 0) (c := sh) in Hs; [exact Hs | lia]). nia.
Qed.

Lemma v_lw_w : forall v, 0 <= v < 2 ^ 32 -> v_lw (Z_to_bv 64 v) = Z_to_bv 64 (sx32 v).
Proof.
  intros v Hv. unfold v_lw. rewrite hs_u64 by lia. apply bv64_mod_eq.
  unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  unfold sx32. rewrite hs_two64_eq, hs_m32_eq.
  destruct (Z.leb_spec 2147483648 v) as [H|H].
  - rewrite <- (Z.mod_unique (v + 2 ^ 31) (2 ^ 32) 1 (v + 2 ^ 31 - 2 ^ 32)) by lia.
    replace (v + 2 ^ 31 - 2 ^ 32 - 2 ^ 31) with (v - 2 ^ 32) by lia.
    replace (v + (2 ^ 64 - 2 ^ 32)) with ((v - 2 ^ 32) + 1 * 2 ^ 64) by lia. rewrite Z.mod_add by lia. reflexivity.
  - rewrite (Z.mod_small (v + 2 ^ 31)) by lia. f_equal. lia.
Qed.

Lemma sx32_range : forall v, 0 <= v < 2 ^ 32 -> 0 <= sx32 v < 2 ^ 64.
Proof. intros v Hv. unfold sx32. rewrite hs_two64_eq, hs_m32_eq. destruct (Z.leb_spec 2147483648 v); lia. Qed.

Lemma c_ltu_w : forall x y, 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 -> c_ltu (Z_to_bv 64 x) (Z_to_bv 64 y) = Z.ltb x y.
Proof. intros x y Hx Hy. unfold c_ltu, bv_ltu. rewrite !hs_u64 by lia. reflexivity. Qed.

Lemma c_eq_w : forall x y, 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 -> c_eq (Z_to_bv 64 x) (Z_to_bv 64 y) = Z.eqb x y.
Proof. intros x y Hx Hy. unfold c_eq, bv_eqb. rewrite !hs_u64 by lia. reflexivity. Qed.

Lemma land_m2_bounds : forall z, z - 1 <= Z.land z (-2) <= z.
Proof.
  intros z. change (-2) with (Z.lnot (Z.ones 1)).
  rewrite <- Z.ldiff_land. rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 1) with 2. pose proof (Z.div_mod z 2 ltac:(lia)) as H. pose proof (Z.mod_pos_bound z 2 ltac:(lia)). lia.
Qed.

Lemma v_jalr_w : forall x imm, 0 <= x < 2 ^ 64 -> - 2048 <= imm < 2048 ->
  v_jalr (Z_to_bv 64 x) imm = Z_to_bv 64 (w64 (Z.land (x + imm) (-2))).
Proof.
  intros x imm Hx Hi. unfold v_jalr, jalr_tgtZ. rewrite hs_u64 by lia.
  pose proof (land_m2_bounds (x + imm)). rewrite w64_bv by lia. reflexivity.
Qed.

Lemma jalr_range : forall x imm, 0 <= x < 2 ^ 64 -> - 2048 <= imm < 2048 -> 0 <= w64 (Z.land (x + imm) (-2)) < 2 ^ 64.
Proof. intros x imm Hx Hi. pose proof (land_m2_bounds (x + imm)). apply w64_range. lia. Qed.

Definition bytes_ok (zs : list Z) : Prop := Forall (fun b => 0 <= b < 256) zs.

Lemma le_bytes : forall zs, bytes_ok zs -> bytes_le_to_Z (map (Z_to_bv 8) zs) = le zs.
Proof.
  induction zs as [|b zs IH]; intros H; [reflexivity|]. inversion H as [|b' zs' Hb Hzs]; subst.
  cbn [map bytes_le_to_Z le]. rewrite IH by exact Hzs. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. lia.
Qed.

Lemma le_range : forall zs, bytes_ok zs -> 0 <= le zs < 2 ^ (8 * Z.of_nat (length zs)).
Proof.
  intros zs H. rewrite <- le_bytes by exact H. pose proof (AX2S.bytes_le_to_Z_bound (map (Z_to_bv 8) zs)) as B.
  rewrite length_map in B. exact B.
Qed.

Lemma tole_bytes : forall n z, map (Z_to_bv 8) (tole n z) = Z_to_le_bytes n z.
Proof.
  induction n as [|n IH]; intros z; [reflexivity|]. cbn [tole map Z_to_le_bytes]. rewrite IH. f_equal.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8).
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia.
Qed.

Lemma tole_ok : forall n z, bytes_ok (tole n z).
Proof.
  induction n as [|n IH]; intros z; [constructor|]. cbn [tole]. constructor; [|apply IH].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound z (2 ^ 8) ltac:(lia)). cbn in *. lia.
Qed.

Lemma length_tole : forall n z, length (tole n z) = n.
Proof. induction n as [|n IH]; intros z; [reflexivity|]. cbn [tole length]. rewrite IH. reflexivity. Qed.

Lemma word_to_le_bytes_w : forall n y, 0 <= y < 2 ^ 64 -> word_to_le_bytes n (Z_to_bv 64 y) = map (Z_to_bv 8) (tole n y).
Proof. intros n y Hy. unfold word_to_le_bytes. rewrite hs_u64 by exact Hy. symmetry. apply tole_bytes. Qed.

Lemma rk_inj : forall r1 r2 : reg, rk r1 = rk r2 -> r1 = r2.
Proof.
  intros r1 r2 H. unfold rk in H. apply bv_eq.
  pose proof (bv_unsigned_in_range 5 r1). pose proof (bv_unsigned_in_range 5 r2).
  apply Z2Pos.inj in H; lia.
Qed.

Lemma rk_x0 : forall r : reg, rk r = xH -> r = 0%bv.
Proof.
  intros r H. unfold rk in H. apply bv_eq. pose proof (bv_unsigned_in_range 5 r).
  change (bv_unsigned (0 : bv 5)%bv) with 0. destruct (Z.eq_dec (bv_unsigned r) 0) as [E|E]; [exact E|].
  exfalso. assert (Z.to_pos (bv_unsigned r + 1) <> 1%positive) by (intros C; apply (f_equal Zpos) in C; rewrite Z2Pos.id in C by lia; lia).
  congruence.
Qed.

Lemma rk_0 : rk 0%bv = xH. Proof. reflexivity. Qed.

Definition RREG (m : tree Z) (regs : bvmap 5 word) : Prop :=
  forall (r : reg) v, zg m (rk r) = Some v -> getr regs r = Z_to_bv 64 v /\ 0 <= v < 2 ^ 64.

Definition setrd (regs : bvmap 5 word) (rd : reg) (v : word) : bvmap 5 word :=
  if bv_eqb rd 0 then regs else regupd regs rd v.

Lemma bv_eqb_true : forall {n} (a b : bv n), bv_eqb a b = true -> a = b.
Proof. intros n a b H. unfold bv_eqb in H. apply Z.eqb_eq in H. apply bv_eq. exact H. Qed.

Lemma zg_zset_same : forall m k v, k <> xH -> zg (zset m k v) k = Some v.
Proof. intros m k v Hk. destruct k; [apply tget_tset_same | apply tget_tset_same | exfalso; exact (Hk eq_refl)]. Qed.

Lemma zg_zset_other : forall m k k' v, k' <> k -> zg (zset m k v) k' = zg m k'.
Proof.
  intros m k k' v Hne. unfold zg, zset.
  destruct k' as [p'|p'|]; [ | | reflexivity];
    (destruct k as [q|q|]; [apply tget_tset_other; congruence | apply tget_tset_other; congruence | reflexivity]).
Qed.

Lemma rreg_set : forall m regs (rd : reg) v, RREG m regs -> 0 <= v < 2 ^ 64 ->
  RREG (zset m (rk rd) v) (setrd regs rd (Z_to_bv 64 v)).
Proof.
  intros m regs rd v HR Hv r w Hw. unfold setrd.
  destruct (bv_eqb rd 0) eqn:E0.
  - apply bv_eqb_true in E0. subst rd. rewrite rk_0 in Hw. exact (HR r w Hw).
  - assert (Hrd : rd <> 0%bv) by (intros C; subst rd; discriminate E0).
    assert (Hk : rk rd <> xH) by (intros C; apply Hrd, rk_x0, C).
    destruct (bv_eq_dec 5 r rd) as [->|Hne].
    + rewrite zg_zset_same in Hw by exact Hk. injection Hw as <-. split; [apply getr_same; exact Hrd | exact Hv].
    + assert (Hkr : rk r <> rk rd) by (intros C; apply Hne, rk_inj, C).
      rewrite getr_other by exact Hne. rewrite zg_zset_other in Hw by exact Hkr. exact (HR r w Hw).
Qed.

Lemma rreg_entry : forall regs ret T n,
  getr regs 1%bv = Z_to_bv 64 ret -> getr regs 10%bv = Z_to_bv 64 T -> getr regs 11%bv = Z_to_bv 64 n ->
  0 <= ret < 2 ^ 64 -> 0 <= T < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
  RREG (hs_regs0 ret T n) regs.
Proof.
  intros regs ret T n H1 H10 H11 R1 R10 R11 r v Hv. unfold hs_regs0, zg in Hv.
  destruct (rk r) as [k|k|] eqn:Ek.
  -
    destruct (Pos.eq_dec (xI k) 11) as [E|E].
    + assert (r = 10%bv) by (apply rk_inj; rewrite Ek, E; reflexivity). subst r. rewrite E in Hv. cbn in Hv. injection Hv as <-. split; assumption.
    + rewrite tget_tset_other in Hv by congruence. rewrite tget_tset_other in Hv by congruence. rewrite tget_tset_other in Hv by (intros C; discriminate C).
      cbn in Hv. discriminate.
  - destruct (Pos.eq_dec (xO k) 12) as [E|E].
    + assert (r = 11%bv) by (apply rk_inj; rewrite Ek, E; reflexivity). subst r. rewrite E in Hv. cbn in Hv. injection Hv as <-. split; assumption.
    + rewrite tget_tset_other in Hv by congruence.
      destruct (Pos.eq_dec (xO k) 2) as [E2|E2].
      * assert (r = 1%bv) by (apply rk_inj; rewrite Ek, E2; reflexivity). subst r. rewrite E2 in Hv. cbn in Hv. injection Hv as <-. split; assumption.
      * rewrite tget_tset_other in Hv by (intros C; discriminate C). rewrite tget_tset_other in Hv by congruence. cbn in Hv. discriminate.
  - injection Hv as <-. apply rk_x0 in Ek. subst r. split; [reflexivity | lia].
Qed.

Definition tbyte (tbl : list (list Z)) (j : Z) : Z := nth (Z.to_nat (j mod 16)) (nth (Z.to_nat (j / 16)) tbl []) 0.

Definition RECS (n : nat) (tbl : list (list Z)) : Prop :=
  length tbl = n /\ Forall (fun rec => length rec = 16%nat /\ bytes_ok rec) tbl.

Lemma lupd_length : forall {A} (l : list A) r f, length (lupd l r f) = length l.
Proof. intros A l. induction l as [|h t IH]; intros r f; [destruct r; reflexivity|]. destruct r; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma lupd_nth_same : forall {A} (l : list A) r f d, (r < length l)%nat -> nth r (lupd l r f) d = f (nth r l d).
Proof. intros A l. induction l as [|h t IH]; intros r f d Hr; [cbn in Hr; lia|]. destruct r; cbn; [reflexivity | apply IH; cbn in Hr; lia]. Qed.

Lemma lupd_nth_other : forall {A} (l : list A) r r' f d, r' <> r -> nth r' (lupd l r f) d = nth r' l d.
Proof.
  intros A l. induction l as [|h t IH]; intros r r' f d Hne; [destruct r; reflexivity|].
  destruct r, r'; cbn; try reflexivity; [lia | apply IH; lia].
Qed.

Lemma Forall_lupd : forall {A} (P : A -> Prop) l r f, Forall P l -> (forall x, P x -> P (f x)) -> Forall P (lupd l r f).
Proof.
  intros A P l. induction l as [|h t IH]; intros r f HP Hf; [destruct r; constructor|].
  inversion HP as [|h' t' Hh Ht]; subst. destruct r; cbn; constructor; auto.
Qed.

Lemma nth_firstn_lt : forall {A} (l : list A) m k d, (k < m)%nat -> nth k (firstn m l) d = nth k l d.
Proof. intros A l. induction l as [|h t IH]; intros m k d Hk; destruct m; cbn; try reflexivity; try lia. destruct k; [reflexivity|]. apply IH. lia. Qed.

Lemma nth_skipn' : forall {A} (l : list A) o k d, nth k (skipn o l) d = nth (o + k) l d.
Proof. intros A l. induction l as [|h t IH]; intros o k d; destruct o; cbn; try reflexivity; [destruct k; reflexivity | apply IH]. Qed.

Lemma splice_length : forall o bs rec, (o + length bs <= length rec)%nat -> length (splice o bs rec) = length rec.
Proof. intros o bs rec H. unfold splice. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Lemma splice_nth : forall o bs rec i d, (o + length bs <= length rec)%nat -> (i < length rec)%nat ->
  nth i (splice o bs rec) d = if (Nat.leb o i && Nat.ltb i (o + length bs))%bool then nth (i - o) bs d else nth i rec d.
Proof.
  intros o bs rec i d H Hi. unfold splice.
  assert (Lf : length (firstn o rec) = o) by (rewrite length_firstn; lia).
  destruct (Nat.ltb_spec i o) as [Hlt|Hge].
  - rewrite app_nth1 by lia. rewrite nth_firstn_lt by exact Hlt.
    destruct (Nat.leb_spec o i); [lia | reflexivity].
  - rewrite app_nth2 by lia. rewrite Lf.
    destruct (Nat.ltb_spec (i - o) (length bs)) as [Hb|Hb].
    + rewrite app_nth1 by exact Hb. destruct (Nat.leb_spec o i); [|lia]. destruct (Nat.ltb_spec i (o + length bs)); [reflexivity | lia].
    + rewrite app_nth2 by exact Hb. rewrite nth_skipn'.
      destruct (Nat.leb_spec o i); [|lia]. destruct (Nat.ltb_spec i (o + length bs)); [lia|]. cbn. f_equal. lia.
Qed.

Lemma in_firstn' : forall {A} (l : list A) m x, In x (firstn m l) -> In x l.
Proof. intros A l m x H. rewrite <- (firstn_skipn m l). apply in_or_app. left. exact H. Qed.
Lemma in_skipn' : forall {A} (l : list A) m x, In x (skipn m l) -> In x l.
Proof. intros A l m x H. rewrite <- (firstn_skipn m l). apply in_or_app. right. exact H. Qed.

Lemma bytes_ok_firstn : forall zs m, bytes_ok zs -> bytes_ok (firstn m zs).
Proof. intros zs m H. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall _ _) H). exact (in_firstn' _ _ _ Hx). Qed.

Lemma bytes_ok_skipn : forall zs m, bytes_ok zs -> bytes_ok (skipn m zs).
Proof. intros zs m H. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall _ _) H). exact (in_skipn' _ _ _ Hx). Qed.

Lemma bytes_ok_splice : forall o bs rec, bytes_ok bs -> bytes_ok rec -> bytes_ok (splice o bs rec).
Proof. intros o bs rec Hb Hr. unfold splice. apply Forall_app; split; [apply bytes_ok_firstn; exact Hr|]. apply Forall_app; split; [exact Hb | apply bytes_ok_skipn; exact Hr]. Qed.

Lemma recs_nth : forall n tbl r, RECS n tbl -> (r < n)%nat -> length (nth r tbl []) = 16%nat /\ bytes_ok (nth r tbl []).
Proof. intros n tbl r [Hl HF] Hr. apply (proj1 (Forall_forall _ _) HF). apply nth_In. lia. Qed.

Lemma divmod16 : forall d k, 0 <= d -> 0 <= k -> d mod 16 + k < 16 -> (d + k) / 16 = d / 16 /\ (d + k) mod 16 = d mod 16 + k.
Proof.
  intros d k Hd Hk H. pose proof (Z.div_mod d 16 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound d 16 ltac:(lia)).
  split.
  - symmetry. apply (Z.div_unique (d + k) 16 (d / 16) (d mod 16 + k)); lia.
  - symmetry. apply (Z.mod_unique (d + k) 16 (d / 16) (d mod 16 + k)); lia.
Qed.

Lemma zld_sound : forall n T tbl a m bs, RECS n tbl -> zld T tbl a m = Some bs ->
  0 <= a - T /\ a - T + Z.of_nat m <= 16 * Z.of_nat n /\ length bs = m /\ bytes_ok bs
  /\ forall k, (k < m)%nat -> nth k bs 0 = tbyte tbl (a - T + Z.of_nat k).
Proof.
  intros n T tbl a m bs HR H. unfold zld in H.
  set (d := a - T) in *.
  destruct (Z.leb 0 d && Z.ltb (d / 16) (Z.of_nat (length tbl)) && Z.leb (d mod 16 + Z.of_nat m) 16)%bool eqn:Hc; [|discriminate].
  injection H as <-. apply andb_prop in Hc as [Hc H3]. apply andb_prop in Hc as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3.
  destruct HR as [Hl HF]. rewrite Hl in H2.
  pose proof (Z.div_mod d 16 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound d 16 ltac:(lia)) as Hmb.
  assert (Hr : (Z.to_nat (d / 16) < n)%nat) by lia.
  destruct (recs_nth n tbl (Z.to_nat (d / 16)) (conj Hl HF) Hr) as [Lr Br].
  split; [exact H1|]. split; [nia|].
  split; [rewrite length_firstn, length_skipn, Lr; lia|].
  split; [apply bytes_ok_firstn, bytes_ok_skipn, Br|].
  intros k Hk. rewrite nth_firstn_lt by exact Hk. rewrite nth_skipn'.
  unfold tbyte. destruct (divmod16 d (Z.of_nat k) H1 ltac:(lia) ltac:(lia)) as [E1 E2]. rewrite E1, E2.
  f_equal. lia.
Qed.

Lemma zstt_sound : forall n T tbl a bs tbl', RECS n tbl -> bytes_ok bs -> zstt T tbl a bs = Some tbl' ->
  0 <= a - T /\ a - T + Z.of_nat (length bs) <= 16 * Z.of_nat n /\ RECS n tbl'
  /\ forall j, 0 <= j -> tbyte tbl' j =
       if (Z.leb (a - T) j && Z.ltb j (a - T + Z.of_nat (length bs)))%bool then nth (Z.to_nat (j - (a - T))) bs 0 else tbyte tbl j.
Proof.
  intros n T tbl a bs tbl' HR Hbs H. unfold zstt in H.
  set (d := a - T) in *.
  destruct (Z.leb 0 d && Z.ltb (d / 16) (Z.of_nat (length tbl)) && Z.leb (d mod 16 + Z.of_nat (length bs)) 16)%bool eqn:Hc; [|discriminate].
  injection H as <-. apply andb_prop in Hc as [Hc H3]. apply andb_prop in Hc as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3.
  destruct HR as [Hl HF]. rewrite Hl in H2.
  pose proof (Z.div_mod d 16 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound d 16 ltac:(lia)) as Hmb.
  set (r := Z.to_nat (d / 16)) in *. set (o := Z.to_nat (d mod 16)) in *.
  assert (Hr : (r < n)%nat) by lia.
  destruct (recs_nth n tbl r (conj Hl HF) Hr) as [Lr Br].
  split; [exact H1|]. split; [nia|].
  split.
  - split; [rewrite lupd_length; exact Hl|]. apply Forall_lupd; [exact HF|].
    intros rec [Lrec Brec]. split; [rewrite splice_length; lia|]. apply bytes_ok_splice; assumption.
  - intros j Hj. unfold tbyte.
    pose proof (Z.div_mod j 16 ltac:(lia)) as Hjm. pose proof (Z.mod_pos_bound j 16 ltac:(lia)) as Hjb.
    destruct (Nat.eq_dec (Z.to_nat (j / 16)) r) as [Er|Er].
    + rewrite Er. rewrite lupd_nth_same by lia. rewrite splice_nth by (rewrite ?Lr; lia).
      assert (Ejr : j / 16 = d / 16) by lia.
      destruct (Nat.leb_spec o (Z.to_nat (j mod 16))) as [Ho|Ho];
      destruct (Nat.ltb_spec (Z.to_nat (j mod 16)) (o + length bs)) as [Hb|Hb]; cbn [andb].
      * destruct (Z.leb_spec d j); [|lia]. destruct (Z.ltb_spec j (d + Z.of_nat (length bs))); [|lia]. cbn [andb].
        f_equal. lia.
      * destruct (Z.leb_spec d j); destruct (Z.ltb_spec j (d + Z.of_nat (length bs))); cbn [andb]; try reflexivity; lia.
      * destruct (Z.leb_spec d j); destruct (Z.ltb_spec j (d + Z.of_nat (length bs))); cbn [andb]; try reflexivity; lia.
      * destruct (Z.leb_spec d j); destruct (Z.ltb_spec j (d + Z.of_nat (length bs))); cbn [andb]; try reflexivity; lia.
    + rewrite lupd_nth_other by exact Er.
      destruct (Z.leb_spec d j); destruct (Z.ltb_spec j (d + Z.of_nat (length bs))); cbn [andb]; try reflexivity.
      exfalso. apply Er. unfold r. f_equal.
      destruct (divmod16 d (j - d) H1 ltac:(lia) ltac:(lia)) as [E1 _]. replace (d + (j - d)) with j in E1 by lia. exact E1.
Qed.

Definition dst_ok (i : instr) : Prop :=
  match i with
  | OpImm _ rd _ _ | ShiftImm _ rd _ _ | Op _ rd _ _ | Load _ _ rd _ _ => rd = 0%bv \/ In (AX2.ridx rd) HS_DSTS
  | _ => True
  end.
Definition dst_okb (i : instr) : bool :=
  match i with
  | OpImm _ rd _ _ | ShiftImm _ rd _ _ | Op _ rd _ _ | Load _ _ rd _ _ => bv_eqb rd 0 || existsb (Nat.eqb (AX2.ridx rd)) HS_DSTS
  | _ => true
  end.
Lemma dst_okb_ok : forall i, dst_okb i = true -> dst_ok i.
Proof.
  intros i H. destruct i; cbn [dst_okb dst_ok] in H |- *; try exact I;
    (apply orb_prop in H as [H|H]; [left; apply bv_eqb_true; exact H | right; apply existsb_exists in H as (x & Hx & Hq); apply Nat.eqb_eq in Hq; rewrite Hq; exact Hx]).
Qed.
Lemma hs_dsts_all : forallb dst_okb HS_CODE = true. Proof. vm_compute. reflexivity. Qed.
Lemma hs_dst : forall k, (k < HS_N)%nat -> dst_ok (nth k HS_CODE Ecall).
Proof.
  intros k Hk. apply dst_okb_ok. pose proof hs_dsts_all as H. rewrite forallb_forall in H. apply H. apply nth_In. exact Hk.
Qed.

Definition KEPT (regs regs' : bvmap 5 word) : Prop := forall r, ~ In (AX2.ridx r) HS_DSTS -> getr regs' r = getr regs r.

Lemma kept_refl : forall regs, KEPT regs regs. Proof. intros regs r _. reflexivity. Qed.
Lemma kept_setrd : forall regs rd v, rd = 0%bv \/ In (AX2.ridx rd) HS_DSTS -> KEPT regs (setrd regs rd v).
Proof.
  intros regs rd v Hd r Hr. unfold setrd. destruct (bv_eqb rd 0) eqn:E; [reflexivity|].
  destruct Hd as [Hd|Hd]; [subst rd; discriminate E|].
  apply getr_other. intros C. subst r. exact (Hr Hd).
Qed.
Lemma kept_trans : forall r1 r2 r3, KEPT r1 r2 -> KEPT r2 r3 -> KEPT r1 r3.
Proof. intros r1 r2 r3 H12 H23 r Hr. rewrite (H23 r Hr). exact (H12 r Hr). Qed.

Lemma rdn1_overlay : forall segs m (a : word) b, m a = Some b -> rdn segs m a 1 = Some [b].
Proof. intros segs m a b H. cbn [rdn]. rewrite H. reflexivity. Qed.

Lemma rdn1_ext : forall segs (m m' : word -> option byte) a, m a = m' a -> rdn segs m a 1 = rdn segs m' a 1.
Proof. intros segs m m' a H. cbn [rdn]. rewrite H. reflexivity. Qed.

Lemma hs_rdn_of_nth : forall segs m n (a : word) (f : nat -> byte),
  bv_unsigned a + Z.of_nat n <= 2 ^ 64 ->
  (forall j, (j < n)%nat -> rdn segs m (Z_to_bv 64 (bv_unsigned a + Z.of_nat j)) 1 = Some [f j]) ->
  rdn segs m a n = Some (map f (seq 0 n)).
Proof.
  intros segs m n; induction n as [|n IH]; intros a f Hnw Hall; [reflexivity|].
  cbn [rdn seq map].
  pose proof (Hall 0%nat ltac:(lia)) as H0. rewrite Z.add_0_r, Z_to_bv_bv_unsigned in H0. cbn [rdn] in H0.
  destruct (match m a with Some b0 => Some b0 | None => seg_rom segs a end) as [b0|]; [|discriminate].
  injection H0 as ->.
  destruct n as [|n'].
  - reflexivity.
  - assert (Hu1 : bv_unsigned (a + 1)%bv = bv_unsigned a + 1) by (apply u_add1; lia).
    rewrite (IH (a + 1)%bv (fun j => f (S j))); [rewrite <- seq_shift, map_map; reflexivity | lia |].
    intros j Hj. rewrite Hu1. replace (bv_unsigned a + 1 + Z.of_nat j) with (bv_unsigned a + Z.of_nat (S j)) by lia.
    apply Hall. lia.
Qed.

Lemma map_nth_seq : forall {A B} (g : A -> B) (l : list A) d, map (fun k => g (nth k l d)) (seq 0 (length l)) = map g l.
Proof.
  intros A B g l d. induction l as [|x l IH]; [reflexivity|].
  cbn [length seq map nth]. f_equal. rewrite <- seq_shift, map_map. exact IH.
Qed.

Lemma mkzt_get : forall l k t q,
  tget q (mkzt l k t) = if (Nat.leb (Pos.to_nat k) (Pos.to_nat q) && Nat.ltb (Pos.to_nat q) (Pos.to_nat k + length l))%bool
                        then nth_error l (Pos.to_nat q - Pos.to_nat k) else tget q t.
Proof.
  induction l as [|i r IH]; intros k t q.
  - cbn [mkzt length]. destruct (Nat.leb_spec (Pos.to_nat k) (Pos.to_nat q)); destruct (Nat.ltb_spec (Pos.to_nat q) (Pos.to_nat k + 0)); cbn; try reflexivity; lia.
  - cbn [mkzt length]. rewrite IH. rewrite Pos2Nat.inj_succ.
    destruct (Pos.eq_dec q k) as [->|Hne].
    + destruct (Nat.leb_spec (S (Pos.to_nat k)) (Pos.to_nat k)); [lia|]. cbn [andb].
      rewrite tget_tset_same. destruct (Nat.leb_spec (Pos.to_nat k) (Pos.to_nat k)); [|lia].
      destruct (Nat.ltb_spec (Pos.to_nat k) (Pos.to_nat k + S (length r))); [|lia]. cbn. rewrite Nat.sub_diag. reflexivity.
    + rewrite tget_tset_other by congruence.
      assert (Pos.to_nat q <> Pos.to_nat k) by (intros C; apply Hne, Pos2Nat.inj, C).
      destruct (Nat.leb_spec (S (Pos.to_nat k)) (Pos.to_nat q)) as [H1|H1];
      destruct (Nat.ltb_spec (Pos.to_nat q) (S (Pos.to_nat k) + length r)) as [H2|H2];
      destruct (Nat.leb_spec (Pos.to_nat k) (Pos.to_nat q)) as [H3|H3];
      destruct (Nat.ltb_spec (Pos.to_nat q) (Pos.to_nat k + S (length r))) as [H4|H4]; cbn [andb]; try lia; try reflexivity.
      replace (Pos.to_nat q - Pos.to_nat k)%nat with (S (Pos.to_nat q - S (Pos.to_nat k))) by lia. reflexivity.
Qed.

Lemma tget_empty : forall {A} q, @tget A q TEmpty = None.
Proof. intros A q. destruct q; reflexivity. Qed.

Lemma zfetch_sound : forall p pc i, zfetch p pc = Some i ->
  exists k, (k < HS_N)%nat /\ pc = p + 4 * Z.of_nat k /\ i = tozi (nth k HS_CODE Ecall).
Proof.
  ltac2:(KReplay.run1z (kr_t_AsanHeapSort ()) [] "#&Gxp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10Q10g000NS11g001bS12g002<S13Q11O1g002^f2f1O2g0044S14Q11f0O2O3g004VS15g0054S16g005QS17g005oS18f2f3O2S19!sb$6LS1:g006iS1;Q19g007IS1<g007gS1=Q1=g008LS1>O1O1S1?O1S1@O2Q17O2!si$91S1Ag009QS1BQ1Af0O2S1CQ12Q1AQ15Q16Q17Q18f3f4O2S1DO2Q1:Q1;Q1DQ!sr-f0O3!sY$!s_45f6O2S1E!s_,E!s_52Q!v<&!sd$!s1%f1g009kS1FQ!vi$:VS1Gg00;6S1Hg00;SS1IQ18f6f7O2S1J!s}&<Q!uf$2!w1$<0S1K!vw$=BS1L!t#$n010!s#$20000Q!wF%5O2S1M!sP%dS1Ng00>>S1OQ1Og00>]S1Pg00?8S1Qf0g00?PS1RO2S1SQ1P!u7$0f8Q1Hf9g00@dS1TQ1@g00AAS1Uf0O1O2S1VO2!ud&1f7g00AaS1Wg00C5S1Xg00CQS1Y!t,$D=S1Zg00ETS1[O4O1S1\O3O2O2i201kpB012!wr$]i211HpB1121i222Hc!s2$2f1!wR64!u]%^!wR,^!wR/S1_g00F@S1`!w[2FQ11Q1GQ1HQ1I!x0,!w1,Q1KO3!vi&!y?$a!vi$F`S1b!tN'JO2S1c!tH'J!tH,S1df1O3!vg'AQ1cQ!tQ+AQ1d!s4$O2!sG-!uH'7f8O2S1eO2!sX0!t1%e!t1,!sD&NQ!x@$!so$!x#-9Q1Hf:Q!wf08Q!w8'!w3'f0!tL39f:O2!tI88f:f;O2!tO40!s%$!u=,f!~X$!sC$g00GCS1f!~z%pB1000S1gQ1f!sK'!sZ'!sG$!sZ$S1h!sO%Q1hQ1ff3f2!sa'g00G_!s`%f1n20!{['1!{\$000i231m!uR$3i241n!s1$4!tq'g!y]$3!s+$4f0!ug&<f=O2S1if!vF$f!s<$iO2!uN4:!uN-!w&&2f1O3!uL'j!s;&1!~]+!s[$!uO/k!uO'k!sR&3f2!sg'g00H?!uR?!uM%!uH1j!uH3!wm$>f?!wm&S1lQ17f3!u$'Q!s6$!w^$H_S1mg00I;S1n!{y&KQ!s1+!|7=8f@fA!xu+!|=,S1o!up%!|?$?O2S1pO3i251t!u'$5f9g00Ihg00K<Q1Y!s|$WQ1ZO4S1qQ1>g00KXS1r!tE$O3S1sg00LEO6!t\A?f@!t\6Q1s!tZ+>!{i%m!sk3o!sK&3!uj3f!#6@&@O2O3i261o!u9$6f0!#7s,Q15g00MZS1tg00N:S1u!tM$Q1uQ1oO1S1vO2g00N\S1wQ1vg00O<S1xQ!sN&g00OSS1y!tZ$qO2S1zO2S1{!#:f%P3S1|!sB%g00PQS1}Q1v!sc'!uI%!u>+!vS'!#8V0S1~g00PhQ!v~$!sL'Q1oO4!vt2~Q1p!y,$R=Q18fAfBO2S20!#8>$R^S21Q!s4$f4O3S22!|6'@O2S2!|D+!z;$BfCO2S24!sC$!~R+25g00SOS26Q!sA&S27g00T0!zW'@!zW$S28O1S29!s<'8fCfDO2S2:!x_$T!sN$IQ2:!sj&;O2Q1;!s6,<O!|_+S2=g00TIS2>!sF%Q1Bg00U0g00UV!w%$V<S2?!u?,@eS2AO3S2B!~U$!uK$2<O2S2CQ2?Q2<!uJ&S2Dg00VXS2Eg00W4S2FQ18fDfEO2S2G!st&HeS2IQ2HQ!#Av&XGS2Jg00XgS2K!xm$YSS2LQ!s3&Z3S2M!sP%ZQS2NQ10f2O2f!sB$oS2OQ10O1O4S2Pg00[MS2Q!s8$g00[kS2Rg00\OS2S!s;']:S2Tg00]YS2UQ2Ug00^9S2Vg00^YS2WQ!sQ&Q2TQ!sG$Q!sB$_=S2X!tU%_hS2Y!u5$7O2S2Zg00`KS2[g00a2S2\!sL%aUS2]!sL$>O2S2^Q!s4&=!zf&S2_O3S2`O4g00b8S2aO7S2bQ1LQ2UO1Q2bO8g00bX!t_,VO2S2cg00c:f0f2Q1B!},$`!#9#&g00clf!v=$Q1`O3dg00dX!tx%f1O3O4S2di274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!~G$:i2;4__x!#;n$;!#6m&!{M%8f0f1!#;j$!s7'1f!y,$e!{V'pB112:!s+$;f0fGfFf9O3i2<7__arith!tB$<!sg,EfFO2S2fO2ei2=2H3!sG$=i2>2H2!s2$>i2?2H1!s2$?i2@6__sat5!s6$@Q22Q25Q27Q2=Q2BQ2DQ!z:%2J!yu$Q!y}&Q!y\&Q!yR&Q!xu9Q!xp$Q!x`$e7S2gQ!xv&!{?$hO4Q2aO7Q2cQ2d!v}%!vq%!vh%Q2@f0!uW&2@e!u@%!u:%!u4%!u&%O4!uu'I!#3b$!vq%m!#Et$e^S2iQ1<!#89+!#3>'j!#86+S2kO1S2lO1S2mO1Q1O!y7$Of0g00f>S2nQ2iQ2;O1O1S2oO!#<,%S2pg00f]S2q!u^$k!uS$2Q1OQ2if!v'$oO3i2A1z!sW$AQ2q!t&$x!su$jO1S2rQ!tn&>O1O1O2Q!sz$g;S2s!sq&1xQ2rQ2ng00gfS2t!u#%uQ2nQ2rO1S2v!#=,+Hg00hES2wQ17Q2jO2S2x!u]/yQ2yO3g00hbS2z!t+$!u$&O1Q1U!sm%!uw&Og00iG!t$'Uf1!sI$f0O1!t>&O!#@2$g00id!#?X$O3i2B1y!uc$Bi2C1x!s1$CS2{Q2uQ2yg00jGS2|!#EB&O!{y'0g00jmS2}!tT$!s%%Hg00kMS2~!uv$xg00l0S3!sV%!s_'2iQ10f!#@c$C!s\$0Q!ut$f0!#Et%CS31g00lUS32Q2jQ2j!~f$0!v=$O<S33!vh$tO1!vG'!sF&!vU,34OBQ2vQ2yQ30!u-02n!t{'0Q1Hf!s[05!tM'6g00mBS37!u>%Q33O<O<g00mfS38!wp'g00nHS39Q1PQ!#9D$2j!#4W%0Q2xQ2j!#I^'f!u;$7!sD/17!#H_$!us%Q!#:o$0Q21Q2GQ1@f7O3Q!#<P-2f!{l%3:O2S3;!#Dj'nbS3<!sD%f8!sZ0IQ18fFfGO2S3=!sc&>!#4W&Q26Q!s<&Q!#<d-GfHO2S3?!#<d/3?!se&@!#<d$!s6+A!#<d+Q2>!s>%Q2AO3!#<6+3AO2Q2?Q3A!~H'2EQ!#;~$HfIO2S3B!ss&CeQ3C!uz$!#4j2NQ10f!wi$D!#4oGg00oSS3E!ss$^!#4r&!xW,FO3S3Gg0106S3HQ3G!#5/A!#8i$Q!}0&0Q35Q35!uo$12:f0f6O1!#7~&!~4&f5!t>/IQ3IO3!#5g5i2D!#7u$6!s6$Di2E!s6%!tM%Ei2F2z!#89$Fi2G2H!s2%!t~$iQ2kO1g010]Q!#5q+!yW$4Q1@f5O3S3JQ23Q2C!#AO%3KQ3<!#AJ$f6O3S3L!yE0!#@P&3M!#CE'3NQ26!s?,O!yB,2f!#Bw0!z]'PO2Q3:!#Bl,3QQ2>!sF%!y1$S3RQ1PQ3;!y+$:!#B9&3S!y/&!zj+TeS3UQ3T!y%7!xw/R!xw9!#;#@Q2[Q2^!xf&S3V!#?|'3VO8!xvAS3W!xS$f!#4c%S3X!s3&1!#>E0S3Yf0!|N$!{I'Zf6O2S3[!yD'!|0%@O2!#;s;!y-%Q3JQ3KQ3LQ3NQ3OQ3QQ3RQ3SQ!v?%!#>'aQ2[Q3F!#=sB!y=&!{<,\!#>''3\!u6BO4O6Q2mg011@Q2k!uEB!x^X!x1-!ueDg!~Q,!x[C!~M$X!#8-%1Hf1!ux/]!x^1Q!xG+!sU'Q3@!#QR,!xTCO2O6Q1uQ2lO1S3^g011`!s3$!#Nr%OQ3^Q!#>{$mQ1OQ1u!#A[%2;!#T>/3_!#AH+!#bh3Q15Q1t!#P\&!#X#$wf0Q!#Q5$Q!#Q0&Q1}f0!#Q&6!t?$3M!#Sy0!#Ti'3`!#bo7CO2S3a!#Bd&f2Q2of0!#Q@1!tp:Q2o!tq$Q2o!tr6!s<$!ts43_!#Rw:!t^&B!#Uo'OQ1z!vJC!#?T&!#E'$3PO1O1S3bO2S3cQ1wQ3bQ1x!sL'!~p%d!tw43b!sH'O2O3S3e!vo1P!vo;f!u78DO2S3g!vo+0Q1yQ1YQ1ZO2S3hg!#B:$!#Y`-!w3B!uY2M!uY%i!w@%3i!uV-Q3hO2!uT5i!uT/Q!xu43a!w6+3h!w6R>!t[%jO2S3k!t^$jQ!w#7j!tQ0!v|0>!v|9!vy8E!#:Z$!vv'Rg012bS3l!v`?!xv6Q1RO2S3m!tv$3eQ!x743gO3!sb$!uJ+!sR%1AQ!#ns/!v-4@!v-%n!wc&n!s_&!#nt4!s`3!#D@$IfJO!#a[%3o!sq%p!sq&p!sq0!#o-8!}41!s~-JfK!s~+q!s~%r!wX=q!#4`0s!{Y/t!w^8IO2S3uO!#io<LQ1HfM!#io0K!#io3!#mt&H3Hc!s3%H!#mu/!w54Z!uB%v!vB&v!vB&S3wQ!#mq3!zM/p!us1!u:$HO2S3xO3Q1b!t8/3rO2S3y!t-$r!t-$S3z!#m\03y!#k_-3z!#m\4!x\9KfL!w\&!u=%{O!#lP0wQ3{!t@$!#mk@MQ1HfN!vz1L!vz4S3|!#mn+!t^9MfN!t^-!t[4!sQ/NfO!sQ-!ts/!tp+!s]&!#kg/Q!#n2/3}Q1Q!#n20w!#ka-3~!#L,%3~Q1Q!#n2014=!#k^L!tb$3}!#k^1!uF/PfQ!wQ/40Q3m!xS%QQ!s3$O2Q!#VB'!s\+QfR!|e'4!s]$2!}/&42O1S4!#Rj'O2S44O3S45!wy%!#Pf%4!s?$6!s4&18Q1HQ46!#@S,4!#CZ,O2S48O3Q!#Vg>2{Q42Q46Q!#U-B31Q32Q41Q4!#TN&41O2O<S49Q44Q48Q!#VT814`!#VQ,0!uA,18!#WZ%2!w@/g015@Q43Q47!#UB;36Q37!u,&49O<!zX+!#MK&34OBO<g015gS4:!wI&!#B='4!#C{-4;O1S4<O1S4=Q4!#po+2w!st+4;O2Q47O3S4>!vjD=!vU0!sn/f0O2S4?!#W;%4@Q!tI%AO1Q30g016NS4B!vZ-u!s_$U!sv-g0173S4CQ4<Q4A!wx&4B!sW'G!tI0<Q4@!s@'!#Q|$<Q1Gf0!}3$4?O3f0!#Y~&!ua,!#|Z$!sz$m!sZ%g017WQ1>!u4%DO1!sw2Q1<f1!~Z$1S4Ef0!#<Z%AQ2qQ4Bf!tn%!sU$4EQ1<!#]T$i2I1p!sN$I!#[2'!$#n$Q4Dg0186!s4$6!ti0!sH&g018Y!t_&O6!sk%f0O1!t7$!uF2g019>S4F!s`%!z#&!sT$n0112A0003001112I1!t[%2!zr%9\S4G!vy%g01:?!vX'4Q4@Q4GQ!{B':ef0O4O1O3e!xF'HQ4;Q4;!|2';O2O<O<Q43!zu$1Q!~T%I!xd$!{ECI!{E$O<f>O4Q4>Q4:Q1Q!#43/RfS!#3U'JO1S4KO1S4L!#4+%?Q1H!#3?&JO!#vV,Q1H!vw,UQ1R!{r%MO2S4N!{J-QQ1UQ2?g01;IS4OQ4L!u<'!t;$P!u<EKQ4P!#3bJJQ4J!vV'J!vV&3mQ4M!#3a7Q!#c20Q2~!~f6Q1R!uW'!z$'!ue,QOBS4RO<f!xG$Ng01;kS4S!sT&!#R~$!sT,TQ!#ab$!w?%TfU!w?+UO2Q!#an-!s7$!#7\/UO2S4VQ4U!#ay,4U!#ay-4V!#ay2!t6%UfV!t6+WO2S4XQ10!tX'8Q3!#]/-4Y!tW3Y!tW3YO2S4ZQ4Y!tW/Y!tW0Z!tW48Q3]!#9L-!tP'!yW'!#}X&XfY!tz+[!tf/\O2S4]!ti-!#6X&\!tn0!s<-S4^Q4\!ts/\!z|/!tx%^!s9+!t}$S4_!#37/!te'YfZO!$#?2S4`O2S4a!tI$1Q18fZf[O2S4bQ1@fMO3S4cQ!#{X1[f!tg$d!#]y%!#?x%4eQ3<Q!s<$fNO3S4f!#f22\f]O2S4g!s^2hQ26Q!s<&S4i!#f5/]f^O2S4j!#_z/4j!sR&kO2Q1;!s6,l!#`,,4mQ2>!sA%!#`,$4n!#f;+4l!~t%4l!tZ&S4o!#f>+^f_O2S4p!s|&qeS4rQ4qp-0p-0!},,!s%'g01<PS4sQ2Kg01=0S4tg01=\S4u!sD%>ES4v!w#$n!s%-t!#8y$wO1S4xO1S4yO2S4zQ!s\$Q!sW/4yO1S4{O1S4|O2g01>nS4}!t&%?WS4~!sW$F!x@'5!sd'4xO2S51O3S52O3O3g01@8S53O2Q!t|$Q4t!t<7|!#F@%!u5'@dS54!s1%AM!ui$@O2S55!t4'{O2S56O3!sr'}!s+$!tc+?!ss$51!sG,!s]%w!t1'!tL-!#Cv$57Q!t?$Q!t2+2tO2S58O3!s$,Q!u>8!tJ$50Q56O3S59Q58!sP:59!s/'1!sK$!sM;6!s/'2!sM0!#`V%!t]-!#c&'!vA$!s+&NQ10f4O2S5:f2!s5&6O2O4f1!sI05O2f3!#ce&O4O4!#g+C!s=8g01B6!#g\UhQ3HQ2Z!#aq&6S5;!#bSI\!s+$]!y4%BZS5!#3^'5=!$%n&?O2S5>O3S5?Q3HQ3E!sT%C?S5@!tM&!$&@'!sf'1S5AO2S5BO3!sC&5<!$&`'1S5CO2S5DO3!#ct+!t~+!v8;CbS5E!sB:DFS5F!vWU3FQ2g!uG%Q5BQ3FO3S5!#eX&g01DjS5H!sf7f8O6S5IO7Q!tEW5G!#iP0!t2:9O6S5JO7O7!v;BQ!v69!tjX!#hU$!y-%3G!v1&K!#kJ'!sa@_Q3HQ!sS+!v;[KQ2[!{3,!tAG!{`,!vJ~!vJ<5B!tyI^!v<$B!v<bB!v<O^!v<T!tKAD!sv0!sr`!#r<$5?!sr4!uGF_!#3<'!s$,!#p<@!s+$;i2J4__x!#O?$Ji2K4__x4!s4$Ki2L4__x!$&I$Li2M4__x!#NT$Mi2N4__p!$6H$Ni2O4__p!#NB$O!#?;:Q28g01ENS5L!#@_%5M!#AM&D!#AD'f6O2S5Nf5!$$>,!#E331Hf!#Xg-5OO2f7!#D~'5O!sB,f8O2!#G`118Q1Hf!#D_-5!#lA,S5Q!#E\&f3Q5Q!#E~,5Q!#Gs,f3!$@[$5R!t/3f8!sJ,f8!sf,f8!se%!sX&!sH%8!sl&S!#E,&e!sA+6f7!ux'!s+D!$:$'!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!#a/%0!vb-3S5T!s;,!#H+&`faO2S5U!#AU%V!#JG,3Q5VQ1;Q!sC&faf`f8f:f3f7f9f;fQfSO!#v6$!$&H%f9f7!$&79P!$&#$!z]%Pi2Q!s6%9!s6$Qi2R2z!{#%Ri2S2H!s2%Si2T2z!$&k$Ti2U2H!s2%U!s+$F!s+$Gi2V4cstr!s4$Vi2W4Hlt!#{Q$Wi2X3Hq!s3%XO4Q45!$8P&}Q4L!#CB+!s9$!#g_4!$Lv,RO2S5W!#nH'8Q4K!#v13!#h=&4!$Vn+QO2O3g01Ek!#R\&!#fG0TQ1HfU!#fG0S!#fG1!#V++SfTO2S5X!wr&YO1S5Zg01FES5[Q1QQ5Z!#oN$5\!t1,SQ1HfT!#KM&UQ5ZO1S5]O2O2O3S5^!tD&RQ1WQ1XQ1Y!sl$ZQ!$Zz$O3S5_!#d8$5\Q2?!#Pb%5YO2S5`!#Sf+!#Vs4Q4OQ5ZQ5`!#V=I5YQ5Y!#U;%5YO2O<S5a!#UV-4QO<Q!#aE45Y!~7/bO1S5cO1S5dQ2n!uc&e!#aM65bO2!sf$`!{Y/S5f!#aZB5d!u6/4@Q!tC%g!#YC$!#a:AQ4CQ5cQ5g!#a5F4HQ5bQ5b!v4'b!#YK%5e!#Ze%!xq%h!#ZeC5ZQ5hQ5aO<O<f@O4S5iQ5f!#\~/4UO1S5jO1S5k!#\m-4!~p-S5lQ4MO2S5m!x^:k!#\N&!st$nO1S5o!tjCjQ5n!#\QJUQ4U!#\Q&U!y:%pO<S5q!#\W%4RO<f3O4S5rQ5mQ!#[S&!#[C1VfW!#VP%S5sO2S5t!#93/5sO!#Ym0!sK%uQ5s!#8x-s!#Ym-5u!#Ym'S5v!#[I/WfXO2S5w!t?&xO2S5y!u8$]Q4_Q!#Wk$4cQ4eQ4fQ4hQ4iQ4mQ4nQ4oQ4rQ4q!v3'!$2v2P!$64_3G!#I}+3FQ2_!#K^'!#?}K2g!#?}-!#?sF!uA'?Q35!#cL,!$NG%2?!$NA$!#;:4f!#a0'f8f;O!$Mn$<Q2?f!#`s,eS5z!s?$!$1J4E!s+$P!#9A$!#9;4!#93$!#9'$!#8|'5[Q5^Q5_Q!$J}$5!$?^$!#7^/TQ1@!#ok$!#jW+6Q5XQ1@Q!|r%!zG45tQ5vQ!xpS!$8bB5;!$88;5M!$O,+9e!v>l!#6Q&5X!#]|+5Y!#]q$!#:A%O2O3!#7X54U!#3Y-{O1S5|O1S5}Q5k!#7P7{O2Q5lO3S5~!#7CC}!#7C2{O1S60!#7CL|Q60!#7CJ{Q5{!#7C&{!#7C&kQ5oQ5qO<fAO4S61Q5~!#6h0WO1S62O1S63!#6h/X!v5,!#6e$64!#6e86!#nK'!sq$5!#8NC62Q65!#6bJWQ4W!#6b&W!#l5/4RO<f4O4S66Q64!#6\45xO2S67!#6K0x!#5z+yQ5x!#6@-x!#6@/y!#6@+68!#ig&[O2S69Q!#i$04`O2S6:!#h_5!$\I&0Q4aQ4`!#hO-!#=},!sI,!#GB'!tE%;!#hO44b!#hI1O2S6<!v^$1!#g],6=!#h=/!#gT26>Q3<!s<%fOO3S6?!sU,4k!sM,@Q26!#g?'6A!#g{+4p!#gr0!#fd$!||%!#fq&6B!#go,6CQ2>!sA%!#go$6D!#go+6B!z4%6B!#go&6E!#go+_f!v~$F!s|&GeS6HQ6G!#OZ$!#O`5!#cT:4z!#e4150Q57O3!#bq-S6I!sf4!#gs&57!sP1J!sP&!sY+6J!#cX2!#cV7!#cL$!#c+&f!$Q8&3O2O!#c8YQ!#bHK`!#ar'Q!#am'5=O3S6KQ5>!#a@L!#Z_n!#a6/=!#^'$6L!#_}A6O6!#Z[Y6L!#a-G7O6!#]_~!#]_<=!tg+!#c`[=!#]50!#cEH!syA>!#\c9!#[oD!$Xw%_Q6K!yv-!#[vL!s+$J!s+$K!s+$N!s+$Oi2Y4__p!#@v$Yi2Z4__p!#\6$Z!~z<!#[E'2e!#[E+3O2f4!#[BA3!#>b,6MO2f5!#7q'6!$Ku,f6!#Z934!#[X$!#Z/%4Q17O2f9!#Z-,6Q17!#?N&f4!$Z}$5N!t^,!#YtQ!#Yh%!s+$Y!s+$Zf0Q5S!t/&8!#I}%afbO2S6N!#6T%OO3Q!#Z-06!#]i,O3Q1;Q!sS&Q6Ofbfa!#Yn%RO<!#CT%!sb%`Q1Hfa!#B_&V!#BT$!#Cmki2[3Hdm!s3$[Q5]g01F`Q5Y!#F\p3WQ3Yf0Q5VfNO2!uU'!#|r&!#:$%!$Sw<!#F;T2O6!%#//!#ZY&5ZO!%#/?SO2S6P!#Ib%6f0g01G>S6Q!$N\,|!$Nx$!sq$O4S6Rg01Gb!sG,5ZQ1ZO5!#\&06RQ5WO!%$k'Y!tb&!so%j!tb&Y!tb0Q!tD-f0O4!tp&TO2S6S!tp,!s=$Y!#Zx&j!#Zx'2S6Tg01HD!t4+Q1[!#^\&R!s+$QQ62!$l5'4Q2sQ1Q!sN$R!$#m%VQ!#[FBjQ4VQ5p!#Ze3!#G<$!#Du367Q68Q!#Cv$6:Q6;Q!#BI$6=Q6>Q6?Q6@Q6AQ6CQ6DQ6EQ6HQ6GQ!#O[o3hQ3lO6!wg4!xQ-6TO4Q6PO3g01Hg!yE,1!s1,3!s4$1f0f0!s^'O!s/$0Q1Og01IDS6U!#6#/!s5'O2S6V!s1%fVg01IdS6WfWO1!sN'WfXO1fW!$=2$JA!$A{$S6XO1g01JbS6Y!s9%i2\2y'n0112B!$;/%012\!s'$!sr36Y!${R$Q4FQ6X!$;e%!s\4i2]2x!sx%C!sB,]!s'$g01KCS6Z!uG'7Q17O4!t3$VQ1@Q!s@/5wO4S6[g01KcS6\f1!#5i%]!u{+Q6VQ!s?%!$>4%S6^!s=%f0!sq,6W!$uj$7O4S6_!s>/Q5PO1S6`Q1HQ1@f1O2O4S6aQ6ai2^1r!u9$^!u9,!$><$i2_1qn200112I!$J8$12_12^i2`1bi2a2b!us%`!s`/112a!u]-[!u:1]!u+,!to/`Q18!tg-bQ6b!tb9!t]7!t01^!s}+f1Q6W!$@5$!s]7!u10!$A%&ai2b1ai2c2a!uR%b!sG,c!s'$!$MC%!ss/000Q2tg01L!$BX$2t!$B,/!u3+g01LmS6cg01MYS6dg01NES6eg01NhS6fQ5CO1S6gQ1<Q1=Q5AO1S6hO1S6iQ2EO3S6jQ6eQ6gQ17!s7&k!s7$fQ!sM%l!s`&1>O1O1!sI&mO4S6n!|~%f0g01OFS6og01P2S6p!sw'<Q5<!tN&q!sa+rQ!t@&f!sD$!t^$sO1S6t!t7'!$'q$!s++!sf$uO1S6v!$G&$!tV+O4!tP'Q6cQ6d!t$$!u4%l!#@u'!tD%w!sR5!tr'6s!sL+x!se$!sR-g01PdS6yQ!v3,vO1S6zQ!v]&O2!tQ6j!sj0Q!v7$QPS6{!sA$r!sp$!ud-!ua%!s%%1?!uZ,!u^6g01RBS6|g01RnS6}!u<,!sk+!wn%S6~O1S70!uQ'71!w=-AO1S72Q1@!sB&3O4S7!t2/SZS75Q6dQ71!vF-u!ss+6Q71O4S77!sZ-TFS78g01U2S79Q1`Q71!se'l!yr+7:O5!wN;!$1<%?O1S7;O1S7<!t>+=Q6jQ7:!x2=5<Q!ug%!x`+7?Q7=!xy,5!s%:7>O1S7@O1S7!v4$B!wA,S7C!ss+D!tI/|g01U^!wA07;!|',7EQ7?Q6eQ72!zC17F!sl0Q!x,/5!t:,GQ7EQ7!{C/!wR&GQ76Q7G!s?/8Q!w2%!sn,A!sn+H!sX$!w70og01VJS7IQ7H!wc'!},:!v$/!uR-J!tL0g01W<S7K!x]$!t>6!uZ$7=!s%$!uG6=!uG$=O4S7L!uJ>6~!tM+M!xC-!z|'N!t@,g01WhS7OQ7K!t+$H!yK178Q!tz/!y3+!z,%P!sv&Q!u8-!sX+!x[00O1S7R!tc+S!t:$!s]0!tP/Q!tP/OQ79!vF$1!ti2!s?+MQ7N!s?2K!s?$S!sq1!{h%7=!yD$!|%0oQ6pQ6x!zD&!#3p;=Q7A!xR1!#6U5!#5P'z!y=0!si+!s5+7C!sr3!sv,!#5z6k!u'2!{u%xQ6r!yA76xQ76Q6x!x;81!sE$:!w}77?!sB$!xA87E!z=$!s^9!zY%!xB66!x%8!s?%?!x[5K!tN$E!sX76x!yN&!xB3!#9}$!v=67?Q6jQ!#3M0!xt%!#3y$!#9k-7!y#37E!#9q26uO!#<8;7?!sx$mO4S7T!sp3?!#:c56s!yX:og01XTS7U!uN$j!zQ66q!z=P1=Q7<!yw;!yE/71!v`5=!#6[4!#4%6x!yi89!y1'=!sB$S7V!v82!xA%!uX%!#3V'W!wu7!#:n9!yB6!wD07I!wD&!#7//!uR&E!sf$3!uk8?!#7#7!{h%E!v+B7E!td&!v+-!up37E!t5$!ub6!}8%!ub9?!#4h4{!{L&!y=/7R!y38!#39$j!ul4!xr&jQ76Q6j!s?/!~u/j!uH27!sM6E!~K&!#3$91!#3$71!uN4!tF3!s[<!#3D5j!#3D:j!#3D:j!w75!z['!#ER7!#7l-1=Q!#AC$XO!#7p7!t;4r!zK$!#AU/oQ7U!s?$k!#9u8!#?I+!t3Cg01YF!sn'g!#B'/Q7:!$u+%Yf0Q1[Q1[n01124!${H$10123!s7?1!s751!s7B0!sHU!s7V!s{x!t4g!sYg1!v-~!v->!tE~!tEP!yi~!yi~!yi$!zU~!zU-!tEE!|,~!|,a!sjg!xl~!xla!s{~!s{4S7Y!sK4g01Z2S7ZQ7ZQ1AQ11g01[FS7[Q6gf!#WI'7Q2Eg01\3!s4%O2dO3S7\O3g01\Vg01]jS7]Q6zf0O2O1Q7Z!%5K2AQ11Q!s|%2Q!s`&^Rg01_fS7^f1O1Q7]Q6lf0O2S7_O2!sj4g01a8Q11f3g01ajQ7^f!t9$!sc,t!sc%`!t'$c>!sH3`O3Q!u_$g01dR!sD6g01ef!s>6i2d1c!vX$d00060!s#-g01g:S7aQ11f4Q!ve-!tt$g!st4_!tR$i2e6signed!s|$e!vE1!sa$i:!sa9!sW1i2f2sz!s:$f0004!te'Q!t`%!uf,jN!su6g01kb!s>6!sv5g01m6S7b!tl'mb!tl9!s%;i2g2op!s~$g000:0!s#6Q!t,&!u&+o6!t31g020JQ72!xT%c!t?-g0214!t`3!sG/!tHIg022H!sm3^!%bP%!uS=!t'CZ!s%ki2h1ii2i2rdi2j3immi2k2rsi2l2r1i2m2r2i2n2shi2o3rs1i2p5shamti2q3rs2i2r2fmi2s4predi2t4succi2u1wi2v2aqi2w2rli2x3csri2y4u!t3$z3fmti2{3rs3i2|2rmi2}3dsti2~3srci303di!#nV$h000S2012i12j!s-33!s-%k12j4112d12l12m12j5012f12e!sE,!s7%!sE&4012g!sB0!s4+n!s4,l12m!t0&o!sM0o12p!s40q5012r12s12t!s:%!s^-0!{`$!sT/!sb5u12v12w!s:%6!s7312q7!sY%!s=3!sp0x!s4,y!s4&z!u40z!s[%12j!su&!sE+q12{12|6!s=5|!sm0|5!sH3!s7I}12~!sj+4013!s{,!s1-n10112600021012A01i311epB0131!#}g$Q1W!#Jj$Q62Q6nQ!#9y5O1S7dO2Q6S!$\A'1Q7dfT!$[Y&!sj,2iQ5sO1!so<fU!$#k%!sZ2xO1S7e!s]<!sV$2Q11f0!$[M+2iQ4[O1!$[R-pB012hQ1B!t/'!sO$7e!sJ-2fVf0!%7?%1f0!%dy%!#}f$!s2%1O4O4O4!s8-?i323HltpB2132!sW'0132i332_H!s2$3!#{]$!%CA/!s/&!sX$!sL$2!$h|$H!uD$AQ3wg023\S7fO!%IP0!%L&-o!#Od&!%P\0Q!%IP$!$,;+3t!$,0>JO2S7g!$'>-!&=$$g024<Q11Q3s!$-4$!tT-!sH%Q!%Lu$m!s>4!$#t/p-0f0Q5Lg025S!z60!uy&0131S7hQ2EQ7g!y_$!sS%oS7iQ3|!$+7$!wQ/!vL,!y$$`01020101!%}#$!vr'212`!x'/!s+%i342Hq!wv$4i352Hx!s2$5!sJ162H!xU$36!xU'72H!wt$37!xT-!yC$37!xNB2!u$-!$7p$AQ1_Q!xI4!v['a!vs9!v@%1M!v@&Q7iQ1]!v;'37!t3/!v5<2!v5'!sR+hi382pc!u?$8!s8$Io").
Qed.

Section Sim.
Variable segs : list Segment.
Variable T : Z.
Variable n : nat.
Variable M0 : word -> option byte.
Hypothesis HT : 0 <= T /\ T + 16 * Z.of_nat n <= 2 ^ 64.
Hypothesis HST : forall d m, 0 <= d -> d + Z.of_nat m <= 16 * Z.of_nat n ->
  RiscvSemantics.store_ok segs M0 (Z_to_bv 64 (T + d)) m = true.

Definition TREL (M : word -> option byte) (tbl : list (list Z)) : Prop :=
  RECS n tbl
  /\ (forall j, 0 <= j < 16 * Z.of_nat n -> rdn segs M (Z_to_bv 64 (T + j)) 1 = Some [Z_to_bv 8 (tbyte tbl j)])
  /\ (forall x, (bv_unsigned x < T \/ T + 16 * Z.of_nat n <= bv_unsigned x) -> M x = M0 x)
  /\ mem_grows M0 M.

Lemma trel_load : forall M tbl a m bs, TREL M tbl -> zld T tbl a m = Some bs -> 0 <= a < 2 ^ 64 ->
  rdn segs M (Z_to_bv 64 a) m = Some (map (Z_to_bv 8) bs) /\ bytes_ok bs /\ length bs = m.
Proof.
  intros M tbl a m bs [HR [Hrd _]] H Ha.
  destruct (zld_sound n T tbl a m bs HR H) as (H0 & H1 & Hlen & Hok & Hnth).
  split; [|split; assumption].
  subst m. rewrite <- (map_nth_seq (Z_to_bv 8) bs 0).
  apply (hs_rdn_of_nth segs M (length bs) (Z_to_bv 64 a) (fun k => Z_to_bv 8 (nth k bs 0))); [rewrite hs_u64 by lia; lia|].
  intros j Hj. rewrite hs_u64 by lia. replace (a + Z.of_nat j) with (T + (a - T + Z.of_nat j)) by lia.
  rewrite Hrd by lia. rewrite Hnth by exact Hj. reflexivity.
Qed.

Lemma trel_store : forall M tbl a bs tbl', TREL M tbl -> bytes_ok bs -> zstt T tbl a bs = Some tbl' -> 0 <= a < 2 ^ 64 ->
  RiscvSemantics.store_ok segs M (Z_to_bv 64 a) (length bs) = true
  /\ TREL (wbytes M (Z_to_bv 64 a) (map (Z_to_bv 8) bs)) tbl'.
Proof.
  intros M tbl a bs tbl' [HR [Hrd [Hfr Hgr]]] Hbs H Ha.
  destruct (zstt_sound n T tbl a bs tbl' HR Hbs H) as (H0 & H1 & HR' & Hby).
  remember (a - T) as d eqn:Ed.
  assert (Hlm : length (map (Z_to_bv 8) bs) = length bs) by apply length_map.
  assert (Hnw : bv_unsigned (Z_to_bv 64 a) + Z.of_nat (length (map (Z_to_bv 8) bs)) <= 2 ^ 64) by (rewrite hs_u64, Hlm by lia; lia).
  split.
  - eapply store_ok_mono; [exact Hgr|]. replace a with (T + d) by lia. apply HST; lia.
  - split; [exact HR'|]. split; [|split].
    + intros j Hj. rewrite (Hby j ltac:(lia)).
      destruct (Z.leb_spec d j) as [Hl|Hl]; destruct (Z.ltb_spec j (d + Z.of_nat (length bs))) as [Hu|Hu]; cbn [andb].
      * apply rdn1_overlay.
        replace (Z_to_bv 64 (T + j)) with (Z_to_bv 64 (bv_unsigned (Z_to_bv 64 a) + Z.of_nat (Z.to_nat (j - d)))) by (rewrite hs_u64 by lia; f_equal; lia).
        rewrite AX2S.wbytes_nth by (rewrite ?Hlm; lia).
        rewrite map_nth. reflexivity.
      * rewrite <- (Hrd j Hj). apply rdn1_ext. apply AX2S.wbytes_out; [exact Hnw|]. rewrite !hs_u64 by lia. rewrite Hlm. lia.
      * rewrite <- (Hrd j Hj). apply rdn1_ext. apply AX2S.wbytes_out; [exact Hnw|]. rewrite !hs_u64 by lia. rewrite Hlm. lia.
      * rewrite <- (Hrd j Hj). apply rdn1_ext. apply AX2S.wbytes_out; [exact Hnw|]. rewrite !hs_u64 by lia. rewrite Hlm. lia.
    + intros x Hx. rewrite AX2S.wbytes_out; [exact (Hfr x Hx) | exact Hnw |]. rewrite !hs_u64 by lia. rewrite Hlm. lia.
    + eapply mem_grows_trans; [exact Hgr | apply wbytes_grows].
Qed.

Ltac gsolve := repeat match goal with |- _ /\ _ => split end.

Definition SIMC (regs : bvmap 5 word) (pc : Z) (M rom : word -> option byte) (st' : zst) : Prop :=
  exists regs' M', RiscvSemantics.step segs (mkst regs (Z_to_bv 64 pc) M rom) = MachineOk (mkst regs' (Z_to_bv 64 (z_pc st')) M' rom)
    /\ RREG (z_regs st') regs' /\ TREL M' (z_tbl st') /\ 0 <= z_pc st' < 2 ^ 64 /\ KEPT regs regs'.

Lemma npc_w : forall pc, 0 <= pc < 2 ^ 64 -> v_addi (Z_to_bv 64 pc) 4 = Z_to_bv 64 (w64 (pc + 4)) /\ 0 <= w64 (pc + 4) < 2 ^ 64.
Proof. intros pc Hpc. split; [apply v_addi_w; lia | apply w64_range; lia]. Qed.

Lemma sim_branch : forall c rs1 rs2 imm w pc m tbl st' regs M rom,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (Branch c rs1 rs2 imm, 4) ->
  dst_ok (Branch c rs1 rs2 imm) -> 0 <= pc < 2 ^ 64 -> zexec T (tozi (Branch c rs1 rs2 imm)) (ZS pc m tbl) = Some st' ->
  RREG m regs -> TREL M tbl -> SIMC regs pc M rom st'.
Proof.
  ltac2:(KReplay.run1z (kr_t_AsanHeapSort ()) [] "#%=Fp%1p%2p%3p%4p%5p'2g01a8S10g026NS11g01NhS12g01BZS13g007gS14g008LS15O1O1S16O1S17O1S18Q18Q11Q12Q13Q14!s+$!sL$!sP%9O1!sE'4!s%1!sq&:O1S1;!s2%<!s,%=g0000S1>g00I;Q1>O1g00YSS1?Q1?!s6$O1g0271S1@g028FQ17!t4-<O1S1AO1S1BO1S1CO2S1DQ1Cg002<S1E!sQ'!tD$O1pB1!t=$FQ1Fg001bS1GQ1EQ1=!t4$92p,4segsg02:4S1HQ1Bf6O2O2g0044S1IQ1=f7O2O3Q1Gg0091S1Jg02:Zf8!sh$3\S1K!sD$Q1Eg01IDg00CQS1LQ1>O2S1MO1S1Ng02;ZS1Of!vR$IQ1Mg01KCS1PQ!sP$g01OFS1Qf=f<f;f:O4g007IS1RQ!vd%SO4O2O3g02<KQ1Qf>!sP%O4!v^$>]S1Tg00GCS1Ug005QS1Vf:!u=$V<S1Wf:g02=^S1XQ1R!wi/Y!s6$!vo$ZO2S1[O2O2S1\!uG%Q1@!u\$>;S1]p,!t2$AaS1^Q1Qf@f?f>f=!tQ%2?PS1_f;f:f9O3O3!u[$@f8!u'&@eS1`f;f8O2g02B6S1af8f;!s4$CKf>f3O2Q1T!tD$Cg02DaS1bQ!wV%>O2Q1SO2!s5%g02F0S1cg00;6S1df>!sC$O1S1e!wn%TQ1UQ1VQ1eO2Q1WQ1eQ!uM%!t1-Q!t++?!t+0Q1cQ1df?!sz+f!sz2f!sz&f!sz&g02GCS1gf<f@!ut$=O5f0!t33A!t37A!t3&!t02!sB$B!tO+h!t?&h!t?,HXfEO1!sY%g019>!}644!xA$!s$,S1iO1S1jg01]jS1kQ19fEO2S1l!t+&l!xu$!sK$m!t4&J0fDQ!sQ%FO2S1ng01;kS1op,1nO1!t}%g00AA!s7%O2S1pg02KES1qQ1YQ!yg%r!t-$VQ1YO2S1s!u\'Z!tG&V!uM$!}]%!}c't!sK'!sY$ug025SS1vg02KmS1w!t&%f1O3pB0000i202HapB0120S1xQ1uQ1v!si'!t'/!sF$y!||$0XGS1zg00XgS1{O1Q1?Q1{!|Z$ZQS1|Q1>f!uH$}g00[MS1~!#4Y&[kS20g00\OS21!s;']:S22g00]YS23Q23g00^9S24g01DFS25Q!sQ&Q22Q!sG$Q24g00^YS26!sB:_=S27!tz%_hS28Q1>Q1V!~0$`KS29g00aUS2:!s>$5O2S2;O4g00b8S2<O7Q!t#9Q!sz$Q2;g00e7S2=g02LQS2>!s<$!t3%YO2S2?Q1BO3S2@O4Q2<O7O7S2Ag00=BS2BQ23O1Q2AO8g00bX!t7,4O2S2Cg00c:f0f2g009QS2DQ1Jg00F@S2EO2!|&$Jg00clf0f2O2Q2EO3dg00dX!u[%f1O3O4S2Fi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xy$4S2G!su$!|g&f0!z0$f0!|V&!s?,1!s?%1!s?&S2H!yH-4S2If0fHf=O2i257__arith!t?$5i266__sat3!s6$6i27!s6%4!s6$7i284cstr!s4$8Q!|I,pQ!|1&R!}e'6!}]$2JO1S2KO2Q!|8+!s4%!|8%XQ1Y!s7$S2L!|C1!{['!|'$2K!|',!{}%!{z0!sb0!sC$rQ1tQ1xQ!|'$Q1zQ!{y/Q1}Q!{e&Q20!yk9!{G8!zAB!z'%jO2S2MQ29Q2;!z%&!zyCQ2=!sd'mO2S2N!za+Q!zY+!t_Ug02M4S2O!t2$!{u%?Q12Q2JO1O3S2PO2!ttUP!ti+O8Q2CQ2F!{1%!z}%!zt%!zl%!zi-j!zi-m!zi,g01IdS2QQ2LO1!zs,2LO2!x>04f0!#7]%LO2f6O!t5%5!z`%!zV'9!zf%!s<%9i2:!s6%!sF%:!zn%O4!#<}'MWS2R!#:j%DO2Q1n!#:j1D!s9$!#:j$S2SeQ2Sg02NdQ1dfE!t]&G!|l%T!{n:3!#Cc$2UO1S2V!{i0V!{i3VO2S2W!{i?V!{iAW!{iB>g01<PS2XQ1{g01=0S2Yg01=\S2Z!sD%>ES2[!#7F$f>S2\Q!s%'g00gfS2]!~/%^O1S2_O1O2Q!s`$Q!s[$Q2^O2!s1']O2S2`O3O3g01@8S2aO2Q!tH$Q2Y!s\1_!sm3\Q!t7$2Q!sg%Q!sb$!}w&!#Be$!#:v+3!uP$|Q1>f2O2f!s:$o!#H@$4!~@x!~5%!#:@$!#EH%2S2b!|OIb!|O$!~:7!tp:A!~\_Q!~W&@!~D$g00oS!}}'bO3S2c!u'Ic!u'$!#3D-U!wN$!~d,!~fCi2;4__x2!s4$;!vY$!~w-!#:I+!~w%2H!sB&2QQ1[O1Q1df2f3O2S2d!|B%2d!{S$!|91!#3-$!s+$;!#34'MO2fKf7f@O4!#384!#3-$!~|02!#F2/2TO1S2!#H@%2!#H@&Q1!#G1$NQ1OfH!#Li&Q!#Ld&Q1Qf0fKfJfIO4Q!#LR&!#KA,Q!#K<$Q!#K7$1fLfKfJO4O1Q1_fHfGfF!#K2,EO2S2fO3Q1gfEfIfDfCfFO5S2gi2<2Hx!uf$<i2=2Hd!s2$=fK!tl,G!tl7g01QPS2hfJfIfH!trFQ2h!uF'!ts%GfFfEO3S2i!tv+DO2S2jO3g02P:S2kfGg01_fS2lfL!|1%m!t&$!yz$D!s1'f0O2S2n!tG'!sC$kfHQ2lfMO1O2f0O3S2o!sC%!sL2JQ2lfO!sL,p!u50!sW%!s4%f!s62Q2kfLQ2lfP!th%q!u:%Q1_Q1J!#5T$6LS2rf!tn&s!#8^%N!yk&PO2O2O1S2t!s?,!#LG$2un010!s#$20000fMfLO3O2Q2B!tH$i2>1xi2?1yn10112>00021012?00!sJ'!s@2>00!w%&IO2S2v!xy%IfM!yA$JO5S2w!xs'@2E!y#%@f1!vO5K!ui+!sw$>!uS%xO3S2y!vZ<Q!v<4Q2rf2!sb%zQ2tQ!ujC!u`6!uF%JO2S2{O3Q2kfMQ2lfQ!wU%|!u',!y03NQ2lfR!xb,}!y08PQ2lfT!sL,~!y0@!uS47!uS$30!xK&S!xd&U!xd&31!s?,!xd%32!ux2RfQ!uxHOO2S3!~J$gfOfSfNfMfPO5S34!x@'A2Ey!s2$A!x@7QQ2lfU!#;q$xO3S35!u`0!uP61O2S36Q31Q!u'<!ti%PO2S37O3g01HgS38!s|,@!vi0@Q1@f0f0!t609f3O2S39!vG&U!v`&W!v`':!s?,!v`&;!t[2TfSO3S3<i2B1oi2C1z!vc%B!vc'C00i2D1epB012D!ub68f2O2S3=!t9&T!tR&V!tR'>!s?,!tR&?!tR2SfRO3S3@!v2+QO2S3Af0O6!w,$@Q3@fQ!#65%@Q3<fRO3g00H_S3B!t]3:f4O2S3C!tD&V!t]&X!t]'D!s?,!t]&E!t]2UfTO3!s}$gfSfWfRfQf0O5i2E3st'!u~$ES3FfIfZ!#]F$S3G!#\l-QLS3HfRfZ!#Fd&f:O2S3IO3Q1\O2S3J!#\7+3HfSf[!sO+;O2O3S3K!#Pm+;!#=J$;!#Pm&3LQ1gfTfXfSfR!uo0<f6O2S3M!uV&X!uo&Z!uo'N!s?,!uo&O!uo2WfVO3!#\o,3HfUf]!tk+=!tk%P!tk,>!tk%>!tk+QfNf^f9f8O3S3R!u]0Wf^!sp+9!#]K/f9!sm%9!#_O'S3S!sb0Xf_O2Q3IO3S3TQ1\Q1gfYf]fXfW!uy0Af;O2S3U!u`&]!uy&_!uy'V!s?,!uy&W!uy2\f[!uy3Zfa!u/+<!uy%X!u2,=!u2%=!uy+Yg01EkS3ZQ1DQ1Dg00=dS3[Q1F!s%$TQ1Gg02RYS3\g02SaS3]O1g02ThS3^!#gv+UdS3_g02W1S3`f^!tN&bO2f]f\O5O2S3ag02XCS3bQ3]Q3_Q3`f1!#cl'YKS3c!v;0Ff@O2S3d!uz&b!v;&d!v;'e!s?,!v;&f!v;2af`O3S3gO1S3hO2f0!tX%!x9&`g02Z_S3iQ3g!#Pq&TQ1af0g02\5S3j!s?$!s=&!#D'&3!#c$%3!#c$,]JS3kf^!#6B$l!y%%O2i2F2M!}5%FO2i2G5regs!s7%Gf\Q3Z!w&/Q3\Q3]O1Q!vs+!vA&]!vi&aO2!x\$!vi$mQ!vd/!sI&Q!v_2Ef?O2S3n!vF&a!v_&c!v_'o!s?,!v_&p!v_2`f_O3S3qO1S3r!v_$[!v_/Q3iQ3qO1!}&%!vZ%Q3j!s:$!vU3r!vU&r!#GR&3kf]f]O2S3s!vP'!vJ%f[g02^[fDf>O2S3tg02_=S3u!{H$>!s=$3Q2r!sF'vO2S3wQ3nQ1JQ!sL+Ff@O3S3x!v{B`!v{&dO2S3yf_f^!v~%z!v~0!sL&!vx%f!#=|&d!vn&fO2S3{!v_%|!sB,!vq&}!vq1S3~O2!t6'!vf'fcf`O2S40!vc&_fbO2S41!v`1~!v`&~!v`-`!s_%!v^&O2S43f1!uy&GfAO3S44g01FES45!u~0!uW93|O2S46!u~+47O3S48Q1TQ!tk%!tb3|!tb&|!#3U&49Q4!s-$:O2S4;O2S4<g00f]S4=!tL,!tI02RQ3yQ3{O2S4>!tI,?!sU+!u-,f0!sb0a!#Z3/e!wV&g!{F%O2!z}$!sr$@O3i2H1m!yw$HS4AQ4=Q1CQ46Q1C!v60!t+/f0!sh,BQ!sk%I1b!sk$IQ2D!s\+47O2Q4>fOO6S4CQ3zg02_`Q3`!z'&f`Q!ys%fefhfgfff]f\fM!tS&!z@%HO2S4D!t]&1Jg02a4S4Ef0Q3HfafhO2S4FO2S4GQ2EO!#SE$I!sh0BO2S4H!sh+Q4E!s?&IO2S4If0O2S4J!sd3JQ2rfH!sc%K!{H$GQ1Jf0!sN-S4!#P-$!#TH$!t&$2s!sF$!z$&2f1O3S4M!#]0&!s;$1f0O3S4N!sX'r!sM$2S4O!t%&1000S4PQ4M!sI,3f!yS$Q!sI-g00H?!#N/$f0n20!|]'1!|^$!#^/&Hi2J1n!s1$J!t{&4PpB112H!s+$Jf0fIfC!tw%Ri2K1HpB212KQ4EQ4DQ4!wF$Sg02bAfHfB!#`D0!#^m,2GQ2If0fLf=!#bJ6!#V+$S4T!sgDFf8!sg?UO4S4VO6Q3Hf`fgO2S4Wf5!s6'!x}$Xf:O6S4YO>O6Q45Q40Q4;fW!s1$1Q4:fV!s1$9Q42fNg02cTS4Zf`O1O4O4O4S4[O4i2L3Exy!vW$Lf0O1g00T0S4\Q44O1S4]Q!#3?H}O2S4^!}t,_O3S4`!#3?<}!#3?%}!#3?'a!#3?%bO2S4cO2S4dQ!#3:;1bQ3yQ1SO2S4e!tD,f!#3:US!#332g!{^&HS4h!#3-&^!#3-14BQ!sN+!~i1_O2Q4efRO6S4i!~i%dj!~iK!~_-Q4GQ1K!~G2!~=0J!sF3JQ!}x1!sE,S4j!}x61KO3Q4\Q4MO1S4k!}t&4\Q4N!v`%1JQ4O!sm&!}d%lQ4k!s@'Q!s@-g02f>!}[D?!s+$>!}V'l!}P$?!s+$>Q4R!}G'SQ!{_$!{V&!{M'm!{M/c!{M,b!{M&aQ42fQQ!{H1nO4!{A,i2M1rn10212I12M01021112D1112J!tK$I!s+$M!#>sA\!#6V%`O2f[fZ!yL%o!y|0\!#Bp53v!z3&`!#:G%b!#Bg%4p!s?,!#>t$4q!#Bg1_f^O3S4rO1S4s!tE,!#Bg-4rO1f\!#Bg'[Q3j!s:$!#Bg14s!}0%4s!#?,,\f\O2S4t!#?,&eO4O4i2N2R!~x%Ni2O2G!s2%O!xU%!xS0!s/&i2P1a!va$Pi2Q2Rx!sW$Qi2R2G!s2%R!sc=!s^%fSf0O6!sR$Kf0O!#gY$K!s6$<!s+$A!y`%f0!za&!#XB+OQ2lfS!#XB$B!s<$!#c?0!#Yj%!#Ta%N!v\$3B!sE5!#Wj-p-0f0g01ENS4uQ1v!#Vj/!u,&012DS4vg00VXS4wQ33f0O6Q4ug025oS4xQ34f0!#8:%!uA0S4!#`|%B!zJ'C01!#~d$!sS$A!s+$B!sY-@!|P%!ut6IQ2lfN!utKH!ut;4vQ4wQ2v!u9&Q4xQ2w!u48@S4z!u4@@!u44=!t_$!#hN?XTS4{!#hNL4{!#hN,2iO3Q2jO3Q!#gy-nQ!#gM'!#g0O!#cd4sQ2uQ2t!#c[S!#f=<2vO3Q!#e|&!#ev-!#eNQz!th[{O3Q!#e,0!#dh'!#dKO30Q32Q31!#cuS33O3Q!#c\&!#cV-!#c8?36!t=@37O3Q!#bxN39Q3;Q3:!#bJ74|!#b@4!~T%!te4=Q3?Q3>!#ae74}O2Q!#a[/4}!#a[,4|fR!}I&!sx/CQ3EQ3D!#a$73FQ3GQ!#`+$3KQ!#_P93MQ3OQ3N!#^z;3PQ3QQ3RQ!#][$!#]G<3UQ3WQ3V!#\q;3XQ3YQ!#\8&Q!#\30!#<=+aQ!#[I5!#;q0dQ3fQ3e!#Zn74~O1S50!#Zn4Q3iQ4~!#Zi0Q3j!s:$!#;L15!$,J$Q5!$56'!#ZV+!xJ$F!s-&!#ZG>!#Y{D3nQ3pQ3o!#YM751O1S52!#YM851!#YM451!u>52!u>&2!u>+!#YD3Q3tQ!#Xo-!#Xc4!#X<@3}Q3|!#Wl153!#Wl2!#I]753!tm&3!tm'!#WQ,54f1Q44Q45Q4`Q!#Id04fQ4hQ!#Gg&f_!#GgE!#Lu%!#Cx/Q!#L-$48Q4<!t,0?Q4AQ!#TY&h3!t,F!#EU%[!t,/!#DzU!#DVH4qQ4p!#D1755O1S56!#D1855!#D1455!yK56!w\&6!w\+!#D$0!uX$N!s+$O!#C7B!sL$Q!s+$!#Ccp!#AR_!#@%u2iGS57!#@%L57!#@%7!#BR<f!#BR-g!#BR+S58!twQj9S59!twN9!tw8!tDR1P2S5:!tDN:!#C@~!#C@/g02jkS5;!$'<%5<!$$'Y!#CN~!~X$5;!$%v%5=!tq[!#CWj5;!$$|%5>!#~R?!#C`r!tF$1O2S5?!tF@!#CiS5;!$#c%5@Q3:Q!$#>95A!#CrJ5;!$#/%5BQ3>Q!#~b95C!#C{25C!#C{,5A!#C{65;!#~S%5DQ3DQ!#~-9!#D+H5;!#|V%5EQ3NQ!#|1=!#D5K5;!#zV%5FQ3VQ!#z1=!#D>k5;!#x\%5GQ3eQ!#x795HO1S5I!#DG85H!#DG45H!#;b4I!#;b%I!#DG~Q5;!#wD%5JQ3oQ!#vw95KO1S5L!#DP9K!#DP5K!uG5L!uG&L!#DP<g02kH!#vN%5Mg02kjS5NQ1W!s:%Q1Uf>fDO2Q5;!sL'OO3S5PQ5JQ1JQ!sR%!wh&QQ1Uf@fFO2S5RQ!#t>$WfGfAO2S5S!#BmElN!#d]Ug02mcS5Tf0Q4!tI$U!#p54!#dl-5TQ!#oy%5V!#oy45;!#oy%5WQ!#oc45<!#oc%W!#o9%5X!#o`&W!#9Z$!sO';!sG'Y!#oZ-5ZQ5X!sI,!#oZ$5[!#oZ/2o1!#oZD!s+$J!tm&5Z!#oU-!#d}+5T!#oF'5\g02oQfHfBQ4TQ4UO4S5]!#eA35^!#Fj5Q1UfAfGO2S5_!#I%D30e!#ijV5U!#ij@5V!#ij45WQ!#iT45<!#iT$1Uf1!v}%`!wi'Uf0!~f%!sO%Y!#iV-5aQ5`!s@'[!#iV/32:!#iVQ5a!#iV85\Q!w;7b!#L-5n200212I!t9$0211000!s'$i2S2b!#G|$S!#K4$!#421!#K-E5OQ4pQ!#h995cO1S5d!#K-9c!#K-5c!#4%4!$Mk%5d!#K-~!#K-~!#K-~!#K-:1VJS5e!#GoMe!#d1~!#d105<!#d1~!#d1^5=!#d1~!#d1F5>!#d1~!#d135?!#d1p5@!#d1=5f!#G=KB!#d1=5g!#G43g!#G4-f!#G47D!#d1c5E!#d1j5F!#d1~!#d1-5G!#d1=5hO1S5i!#Fh9h!#Fh5h!#7D4i!#7D%i!#Fh~Q5J!#d1>jO1S5k!#F_9j!#F_5j!u>5k!u>&k!#d1=5MQ!#F+-5QQ5RQ54f1Q!#Ei%!#@\@2Z!#@\D!#Al&!#b_0!#Ac%!#Fp?33o!t,Fb!#b_6!#>^:!#>Xd!#b`<lO1S5m!#>X9l!#>X5l!wz5m!wz&m!#>X~!#>X~!#>Xun0112I010601!s$,f=f:O2i2T3Rtg!s[$Ti2U3H!s3&Ui2V2Ri!s2$Vi2W4Rnpc!sv$Wi2X4H!s4'X!v8'1!v8:i2Y3HT!$J|$Yi2Z2HR!s2$Z!tq%i2[3H!sr&[i2\2_!#KD$\!u2%i2]2H!$Y%$]i2^2Hf!s2$^i2_3ro!$An$_i2`1M!s1$`i2a4regs!s4$!%,c$Ei2b3tbl!s3$!$A[$Hi2c2!tC&ci2d1w!s1$di2e3im!s|%ei2f3rs!~I%fi2g3rs!%$a$gi2h1!sc%ho").
Qed.

Lemma sim_jal : forall rd imm w pc m tbl st' regs M rom,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (Jal rd imm, 4) ->
  dst_ok (Jal rd imm) -> 0 <= pc < 2 ^ 64 -> zexec T (tozi (Jal rd imm)) (ZS pc m tbl) = Some st' ->
  RREG m regs -> TREL M tbl -> SIMC regs pc M rom st'.
Proof.
  intros rd imm w pc m tbl st' regs M rom Hf He Hd _ Hpc Hx HR HT'.
  cbn [tozi] in Hx. destruct (bv_eqb rd 0) eqn:E0; [|discriminate]. apply bv_eqb_true in E0. subst rd.
  cbn [zexec z_pc z_regs z_tbl] in Hx. injection Hx as <-.
  pose proof (imm21_range imm) as Ri.
  exists regs, M. cbn [z_pc z_regs z_tbl].
  refine (conj _ (conj HR (conj HT' (conj _ (kept_refl regs))))); [|apply w64_range; lia].
  rewrite (step_jal_x0 segs regs _ M rom w imm Hf He Hd). unfold btgt. rewrite v_addi_w by lia. reflexivity.
Qed.

Lemma sim_jalr : forall rd rs imm w pc m tbl st' regs M rom,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (Jalr rd rs imm, 4) ->
  dst_ok (Jalr rd rs imm) -> 0 <= pc < 2 ^ 64 -> zexec T (tozi (Jalr rd rs imm)) (ZS pc m tbl) = Some st' ->
  RREG m regs -> TREL M tbl -> SIMC regs pc M rom st'.
Proof.
  intros rd rs imm w pc m tbl st' regs M rom Hf He Hd _ Hpc Hx HR HT'.
  cbn [tozi] in Hx. destruct (bv_eqb rd 0) eqn:E0; [|discriminate]. apply bv_eqb_true in E0. subst rd.
  cbn [zexec z_pc z_regs z_tbl] in Hx.
  destruct (zg m (rk rs)) as [x|] eqn:Ex; [|discriminate]. injection Hx as <-.
  destruct (HR rs x Ex) as [Gx Rx]. pose proof (imm12_range imm) as Ri.
  exists regs, M. cbn [z_pc z_regs z_tbl].
  refine (conj _ (conj HR (conj HT' (conj _ (kept_refl regs))))); [|apply jalr_range; lia].
  rewrite (step_jalr_x0 segs regs _ M rom w rs imm _ Hf He Hd eq_refl). rewrite Gx. rewrite v_jalr_w by lia. reflexivity.
Qed.

Lemma sim_load : forall sz sg rd rs imm w pc m tbl st' regs M rom,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (Load sz sg rd rs imm, 4) ->
  dst_ok (Load sz sg rd rs imm) -> 0 <= pc < 2 ^ 64 -> zexec T (tozi (Load sz sg rd rs imm)) (ZS pc m tbl) = Some st' ->
  RREG m regs -> TREL M tbl -> SIMC regs pc M rom st'.
Proof.
  intros sz sg rd rs imm w pc m tbl st' regs M rom Hf He Hd Hdst Hpc Hx HR HT'.
  destruct (npc_w pc Hpc) as [Hnpc Rnpc]. pose proof (imm12_range imm) as Ri.
  destruct sz, sg; cbn [tozi zexec z_pc z_regs z_tbl] in Hx; try discriminate.
  -
    destruct (zg m (rk rs)) as [x|] eqn:Ex; [|discriminate]. destruct (HR rs x Ex) as [Gx Rx].
    assert (Ra : 0 <= w64 (x + bv_signed imm) < 2 ^ 64) by (apply w64_range; lia).
    destruct (zld T tbl (w64 (x + bv_signed imm)) 4) as [bs|] eqn:Hl; [|discriminate]. injection Hx as <-.
    destruct (trel_load M tbl _ 4 bs HT' Hl Ra) as (Hrd & Hok & Hlen).
    pose proof (le_range bs Hok) as Rle. rewrite Hlen in Rle. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32) in Rle.
    exists (setrd regs rd (Z_to_bv 64 (sx32 (le bs)))), M. cbn [z_pc z_regs z_tbl].
    refine (conj _ (conj (rreg_set m regs rd _ HR (sx32_range _ Rle)) (conj HT' (conj Rnpc (kept_setrd regs rd _ Hdst))))).
    rewrite (step_lw segs regs _ M rom w rd rs imm (map (Z_to_bv 8) bs) (Z_to_bv 64 (le bs)) Hf He Hd).
    + rewrite Hnpc, <- (v_lw_w (le bs) Rle). reflexivity.
    + rewrite Gx, v_addi_w by lia. exact Hrd.
    + rewrite le_bytes by exact Hok. rewrite hs_u64 by lia. reflexivity.
  -
    destruct (zg m (rk rs)) as [x|] eqn:Ex; [|discriminate]. destruct (HR rs x Ex) as [Gx Rx].
    assert (Ra : 0 <= w64 (x + bv_signed imm) < 2 ^ 64) by (apply w64_range; lia).
    destruct (zld T tbl (w64 (x + bv_signed imm)) 8) as [bs|] eqn:Hl; [|discriminate]. injection Hx as <-.
    destruct (trel_load M tbl _ 8 bs HT' Hl Ra) as (Hrd & Hok & Hlen).
    pose proof (le_range bs Hok) as Rle. rewrite Hlen in Rle. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64) in Rle.
    exists (setrd regs rd (Z_to_bv 64 (le bs))), M. cbn [z_pc z_regs z_tbl].
    refine (conj _ (conj (rreg_set m regs rd _ HR Rle) (conj HT' (conj Rnpc (kept_setrd regs rd _ Hdst))))).
    rewrite (step_ld segs regs _ M rom w rd rs imm (map (Z_to_bv 8) bs) (Z_to_bv 64 (le bs)) Hf He Hd).
    + rewrite Hnpc. reflexivity.
    + rewrite Gx, v_addi_w by lia. exact Hrd.
    + rewrite le_bytes by exact Hok. rewrite hs_u64 by lia. reflexivity.
Qed.

Lemma sim_store : forall sz rs1 rs2 imm w pc m tbl st' regs M rom,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (Store sz rs1 rs2 imm, 4) ->
  dst_ok (Store sz rs1 rs2 imm) -> 0 <= pc < 2 ^ 64 -> zexec T (tozi (Store sz rs1 rs2 imm)) (ZS pc m tbl) = Some st' ->
  RREG m regs -> TREL M tbl -> SIMC regs pc M rom st'.
Proof.
  intros sz rs1 rs2 imm w pc m tbl st' regs M rom Hf He Hd _ Hpc Hx HR HT'.
  destruct (npc_w pc Hpc) as [Hnpc Rnpc]. pose proof (imm12_range imm) as Ri.
  destruct sz; cbn [tozi zexec z_pc z_regs z_tbl] in Hx; try discriminate;
    (destruct (zg m (rk rs1)) as [x|] eqn:Ex; [|discriminate]; destruct (zg m (rk rs2)) as [y|] eqn:Ey; [|discriminate];
     destruct (HR rs1 x Ex) as [Gx Rx]; destruct (HR rs2 y Ey) as [Gy Ry];
     assert (Ra : 0 <= w64 (x + bv_signed imm) < 2 ^ 64) by (apply w64_range; lia)).
  - destruct (zstt T tbl (w64 (x + bv_signed imm)) (tole 4 y)) as [tbl'|] eqn:Hs; [|discriminate]. injection Hx as <-.
    destruct (trel_store M tbl _ (tole 4 y) tbl' HT' (tole_ok 4 y) Hs Ra) as [Hok HT''].
    rewrite length_tole in Hok.
    exists regs, (wbytes M (Z_to_bv 64 (w64 (x + bv_signed imm))) (map (Z_to_bv 8) (tole 4 y))). cbn [z_pc z_regs z_tbl].
    refine (conj _ (conj HR (conj HT'' (conj Rnpc (kept_refl regs))))).
    rewrite (step_sw_val segs regs _ M rom w rs1 rs2 imm Hf He Hd) by (rewrite Gx, v_addi_w by lia; exact Hok).
    rewrite Hnpc, Gx, Gy, v_addi_w by lia. rewrite word_to_le_bytes_w by exact Ry. reflexivity.
  - destruct (zstt T tbl (w64 (x + bv_signed imm)) (tole 8 y)) as [tbl'|] eqn:Hs; [|discriminate]. injection Hx as <-.
    destruct (trel_store M tbl _ (tole 8 y) tbl' HT' (tole_ok 8 y) Hs Ra) as [Hok HT''].
    rewrite length_tole in Hok.
    exists regs, (wbytes M (Z_to_bv 64 (w64 (x + bv_signed imm))) (map (Z_to_bv 8) (tole 8 y))). cbn [z_pc z_regs z_tbl].
    refine (conj _ (conj HR (conj HT'' (conj Rnpc (kept_refl regs))))).
    rewrite (step_sd_val segs regs _ M rom w rs1 rs2 imm Hf He Hd) by (rewrite Gx, v_addi_w by lia; exact Hok).
    rewrite Hnpc, Gx, Gy, v_addi_w by lia. rewrite word_to_le_bytes_w by exact Ry. reflexivity.
Qed.

Lemma sim_opimm : forall op rd rs imm w pc m tbl st' regs M rom,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (OpImm op rd rs imm, 4) ->
  dst_ok (OpImm op rd rs imm) -> 0 <= pc < 2 ^ 64 -> zexec T (tozi (OpImm op rd rs imm)) (ZS pc m tbl) = Some st' ->
  RREG m regs -> TREL M tbl -> SIMC regs pc M rom st'.
Proof.
  intros op rd rs imm w pc m tbl st' regs M rom Hf He Hd Hdst Hpc Hx HR HT'.
  destruct (npc_w pc Hpc) as [Hnpc Rnpc]. pose proof (imm12_range imm) as Ri.
  destruct op; cbn [tozi zexec z_pc z_regs z_tbl] in Hx; try discriminate.
  destruct (zg m (rk rs)) as [x|] eqn:Ex; [|discriminate]. destruct (HR rs x Ex) as [Gx Rx]. injection Hx as <-.
  assert (Rv : 0 <= w64 (x + bv_signed imm) < 2 ^ 64) by (apply w64_range; lia).
  exists (setrd regs rd (Z_to_bv 64 (w64 (x + bv_signed imm)))), M. cbn [z_pc z_regs z_tbl].
  refine (conj _ (conj (rreg_set m regs rd _ HR Rv) (conj HT' (conj Rnpc (kept_setrd regs rd _ Hdst))))).
  rewrite (step_addi segs regs _ M rom w rd rs imm Hf He Hd). rewrite Hnpc, Gx, v_addi_w by lia. reflexivity.
Qed.

Lemma sim_shiftimm : forall op rd rs sh w pc m tbl st' regs M rom,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (ShiftImm op rd rs sh, 4) ->
  dst_ok (ShiftImm op rd rs sh) -> 0 <= pc < 2 ^ 64 -> zexec T (tozi (ShiftImm op rd rs sh)) (ZS pc m tbl) = Some st' ->
  RREG m regs -> TREL M tbl -> SIMC regs pc M rom st'.
Proof.
  intros op rd rs sh w pc m tbl st' regs M rom Hf He Hd Hdst Hpc Hx HR HT'.
  destruct (npc_w pc Hpc) as [Hnpc Rnpc]. pose proof (sh6_range sh) as Rs.
  destruct op; cbn [tozi zexec z_pc z_regs z_tbl] in Hx; try discriminate;
    (destruct (zg m (rk rs)) as [x|] eqn:Ex; [|discriminate]; destruct (HR rs x Ex) as [Gx Rx]; injection Hx as <-).
  - exists (setrd regs rd (Z_to_bv 64 (Z.land (Z.shiftl x (bv_unsigned sh)) (hs_two64 - 1)))), M. cbn [z_pc z_regs z_tbl].
    refine (conj _ (conj (rreg_set m regs rd _ HR (slli_range _ _)) (conj HT' (conj Rnpc (kept_setrd regs rd _ Hdst))))).
    rewrite (step_slli segs regs _ M rom w rd rs sh Hf He Hd). rewrite Hnpc, Gx, v_slli_w by lia. reflexivity.
  - exists (setrd regs rd (Z_to_bv 64 (Z.shiftr x (bv_unsigned sh)))), M. cbn [z_pc z_regs z_tbl].
    refine (conj _ (conj (rreg_set m regs rd _ HR (srli_range x (bv_unsigned sh) Rx ltac:(lia))) (conj HT' (conj Rnpc (kept_setrd regs rd _ Hdst))))).
    rewrite (step_srli segs regs _ M rom w rd rs sh Hf He Hd). rewrite Hnpc, Gx, v_srli_w by lia. reflexivity.
Qed.

Lemma sim_op : forall op rd r1 r2 w pc m tbl st' regs M rom,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (Op op rd r1 r2, 4) ->
  dst_ok (Op op rd r1 r2) -> 0 <= pc < 2 ^ 64 -> zexec T (tozi (Op op rd r1 r2)) (ZS pc m tbl) = Some st' ->
  RREG m regs -> TREL M tbl -> SIMC regs pc M rom st'.
Proof.
  intros op rd r1 r2 w pc m tbl st' regs M rom Hf He Hd Hdst Hpc Hx HR HT'.
  destruct (npc_w pc Hpc) as [Hnpc Rnpc].
  destruct op; cbn [tozi zexec z_pc z_regs z_tbl] in Hx; try discriminate.
  destruct (zg m (rk r1)) as [x|] eqn:Ex; [|discriminate]. destruct (zg m (rk r2)) as [y|] eqn:Ey; [|discriminate].
  destruct (HR r1 x Ex) as [Gx Rx]. destruct (HR r2 y Ey) as [Gy Ry]. injection Hx as <-.
  assert (Rv : 0 <= w64 (x + y) < 2 ^ 64) by (apply w64_range; lia).
  exists (setrd regs rd (Z_to_bv 64 (w64 (x + y)))), M. cbn [z_pc z_regs z_tbl].
  refine (conj _ (conj (rreg_set m regs rd _ HR Rv) (conj HT' (conj Rnpc (kept_setrd regs rd _ Hdst))))).
  rewrite (step_add segs regs _ M rom w rd r1 r2 Hf He Hd). rewrite Hnpc, Gx, Gy, v_add_w by lia. reflexivity.
Qed.

Lemma zexec_sim : forall i w pc m tbl st' regs M rom,
  fetch_word segs (Z_to_bv 64 pc) = Some w -> is_ecall w = false -> decode_any w = Some (i, 4) -> dst_ok i ->
  0 <= pc < 2 ^ 64 -> zexec T (tozi i) (ZS pc m tbl) = Some st' -> RREG m regs -> TREL M tbl -> SIMC regs pc M rom st'.
Proof.
  intros i w pc m tbl st' regs M rom Hf He Hd Hdst Hpc Hx HR HT'.
  destruct i; try (exfalso; cbn [tozi zexec] in Hx; discriminate).
  - eapply sim_jal; eassumption.
  - eapply sim_jalr; eassumption.
  - eapply sim_branch; eassumption.
  - eapply sim_load; eassumption.
  - eapply sim_store; eassumption.
  - eapply sim_opimm; eassumption.
  - eapply sim_shiftimm; eassumption.
  - eapply sim_op; eassumption.
Qed.

Variable p : Z.
Hypothesis Hp : 0 <= p /\ p + 4 * Z.of_nat HS_N <= 2 ^ 64.
Hypothesis HF : forall k, (k < HS_N)%nat -> fetch_word segs (Z_to_bv 64 (p + 4 * Z.of_nat k)) = Some (nth k HS_WORDS (Z_to_bv 32 0)).

Definition hres_st (r : hres) : option zst := match r with HDone st => Some st | HMore st => Some st | HFail => None end.

Lemma hs_steps_sim : forall fuel st st' regs M rom,
  hres_st (hs_steps p T fuel st) = Some st' -> 0 <= z_pc st < 2 ^ 64 -> RREG (z_regs st) regs -> TREL M (z_tbl st) ->
  exists regs' M', msteps segs (mkst regs (Z_to_bv 64 (z_pc st)) M rom) (mkst regs' (Z_to_bv 64 (z_pc st')) M' rom)
    /\ RREG (z_regs st') regs' /\ TREL M' (z_tbl st') /\ 0 <= z_pc st' < 2 ^ 64 /\ KEPT regs regs'.
Proof.
  induction fuel as [|f IH]; intros st st' regs M rom Hr Hpc HR HT'.
  - cbn [hs_steps hres_st] in Hr. injection Hr as <-. exists regs, M. split; [apply mst_refl|].
    split; [exact HR|]. split; [exact HT'|]. split; [exact Hpc | apply kept_refl].
  - cbn [hs_steps] in Hr.
    destruct (zfetch p (z_pc st)) as [i|] eqn:Hfe.
    + destruct (zexec T i st) as [st1|] eqn:Hx; [|discriminate].
      destruct (zfetch_sound p (z_pc st) i Hfe) as (k & Hk & Epc & Ei). subst i.
      destruct st as [pc m tbl]. cbn [z_pc z_regs z_tbl] in *.
      pose proof (HF k Hk) as Hf. rewrite <- Epc in Hf.
      destruct (zexec_sim (nth k HS_CODE Ecall) _ pc m tbl st1 regs M rom Hf (hs_no_ecall k Hk) (hs_decode k Hk) (hs_dst k Hk) Hpc Hx HR HT')
        as (regs1 & M1 & Hst & HR1 & HT1 & Hpc1 & Hk1).
      destruct (IH st1 st' regs1 M1 rom Hr Hpc1 HR1 HT1) as (regs2 & M2 & Hms & HR2 & HT2 & Hpc2 & Hk2).
      exists regs2, M2. split; [|split; [exact HR2 | split; [exact HT2 | split; [exact Hpc2 | eapply kept_trans; eassumption]]]].
      eapply mst_step; [reflexivity | exact Hst | exact Hms].
    + cbn [hres_st] in Hr. injection Hr as <-. exists regs, M. split; [apply mst_refl|].
      split; [exact HR|]. split; [exact HT'|]. split; [exact Hpc | apply kept_refl].
Qed.

Lemma hs_run_sim : forall fuel st st' regs M rom,
  hs_run p T fuel st = Some st' -> 0 <= z_pc st < 2 ^ 64 -> RREG (z_regs st) regs -> TREL M (z_tbl st) ->
  exists regs' M', msteps segs (mkst regs (Z_to_bv 64 (z_pc st)) M rom) (mkst regs' (Z_to_bv 64 (z_pc st')) M' rom)
    /\ RREG (z_regs st') regs' /\ TREL M' (z_tbl st') /\ 0 <= z_pc st' < 2 ^ 64 /\ KEPT regs regs'.
Proof.
  induction fuel as [|f IH]; intros st st' regs M rom Hr Hpc HR HT'; [discriminate|].
  cbn [hs_run] in Hr.
  destruct (hs_steps p T HS_CHUNK st) as [st1|st1|] eqn:Hs; [injection Hr as <- | | discriminate].
  - apply (hs_steps_sim HS_CHUNK st st1 regs M rom); [rewrite Hs; reflexivity | exact Hpc | exact HR | exact HT'].
  - destruct (hs_steps_sim HS_CHUNK st st1 regs M rom ltac:(rewrite Hs; reflexivity) Hpc HR HT') as (regs1 & M1 & Hms1 & HR1 & HT1 & Hpc1 & Hk1).
    destruct (IH st1 st' regs1 M1 rom Hr Hpc1 HR1 HT1) as (regs2 & M2 & Hms2 & HR2 & HT2 & Hpc2 & Hk2).
    exists regs2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HR2|]. split; [exact HT2|]. split; [exact Hpc2 | eapply kept_trans; eassumption].
Qed.

End Sim.

Lemma chunk16_recs : forall n l, length l = (16 * n)%nat -> bytes_ok l -> RECS n (chunk16 n l).
Proof.
  induction n as [|n IH]; intros l Hl Hok; [split; [reflexivity | constructor]|].
  cbn [chunk16]. destruct (IH (skipn 16 l) ltac:(rewrite length_skipn; lia) (bytes_ok_skipn l 16 Hok)) as [L F].
  split; [cbn [length]; rewrite L; reflexivity|]. constructor; [|exact F].
  split; [rewrite length_firstn; lia | apply bytes_ok_firstn; exact Hok].
Qed.

Lemma chunk16_tbyte : forall n l j, length l = (16 * n)%nat -> 0 <= j < 16 * Z.of_nat n ->
  tbyte (chunk16 n l) j = nth (Z.to_nat j) l 0.
Proof.
  induction n as [|n IH]; intros l j Hl Hj; [lia|]. cbn [chunk16]. unfold tbyte.
  destruct (Z_lt_le_dec j 16) as [Hs|Hs].
  - rewrite (Z.div_small j 16) by lia. rewrite (Z.mod_small j 16) by lia. cbn [Z.to_nat nth].
    apply nth_firstn_lt. lia.
  - assert (E1 : j / 16 = (j - 16) / 16 + 1).
    { replace j with ((j - 16) + 1 * 16) at 1 by lia. rewrite Z.div_add by lia. reflexivity. }
    assert (E2 : j mod 16 = (j - 16) mod 16).
    { replace j with ((j - 16) + 1 * 16) at 1 by lia. apply Z.mod_add. lia. }
    assert (Hd : 0 <= (j - 16) / 16) by (apply Z.div_pos; lia).
    rewrite E1, E2. rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm. cbn [Nat.add]. change (Z.to_nat 1) with 1%nat. cbn [Nat.add nth].
    fold (tbyte (chunk16 n (skipn 16 l)) (j - 16)).
    rewrite IH by (rewrite ?length_skipn; lia). rewrite nth_skipn'. f_equal. lia.
Qed.

Definition hsort_spec (segs : list Segment) (p : Z) : Prop :=
  forall (T : Z) (n : nat) (M : word -> option byte) (regs : bvmap 5 word) (rom : word -> option byte) (ret : Z) (tz : list Z) fuel st',
    0 <= T < 2 ^ 64 -> T + 16 * Z.of_nat n <= 2 ^ 64 -> 0 <= ret < 2 ^ 64 ->
    getr regs 1%bv = Z_to_bv 64 ret -> getr regs 10%bv = Z_to_bv 64 T -> getr regs 11%bv = Z_to_bv 64 (Z.of_nat n) ->
    length tz = (16 * n)%nat -> bytes_ok tz ->
    (forall j, 0 <= j < 16 * Z.of_nat n -> rdn segs M (Z_to_bv 64 (T + j)) 1 = Some [Z_to_bv 8 (nth (Z.to_nat j) tz 0)]) ->
    (forall d m, 0 <= d -> d + Z.of_nat m <= 16 * Z.of_nat n -> RiscvSemantics.store_ok segs M (Z_to_bv 64 (T + d)) m = true) ->
    hs_run p T fuel (ZS p (hs_regs0 ret T (Z.of_nat n)) (chunk16 n tz)) = Some st' ->
    exists regs' M', msteps segs (mkst regs (Z_to_bv 64 p) M rom) (mkst regs' (Z_to_bv 64 (z_pc st')) M' rom)
      /\ KEPT regs regs' /\ RECS n (z_tbl st')
      /\ (forall j, 0 <= j < 16 * Z.of_nat n -> rdn segs M' (Z_to_bv 64 (T + j)) 1 = Some [Z_to_bv 8 (tbyte (z_tbl st') j)])
      /\ (forall x, (bv_unsigned x < T \/ T + 16 * Z.of_nat n <= bv_unsigned x) -> M' x = M x)
      /\ mem_grows M M'.

Theorem hsort_spec_of_code : forall segs p, 0 <= p -> p + 4 * Z.of_nat HS_N <= 2 ^ 64 ->
  (forall k, (k < HS_N)%nat -> fetch_word segs (Z_to_bv 64 (p + 4 * Z.of_nat k)) = Some (nth k HS_WORDS (Z_to_bv 32 0))) ->
  hsort_spec segs p.
Proof.
  intros segs p Hp0 Hp1 HF T n M regs rom ret tz fuel st' [HT0 HT0'] HT1 Hret G1 G10 G11 Hlen Hok Hrd Hst Hrun.
  assert (RN : 0 <= Z.of_nat n < 2 ^ 64) by lia.
  assert (Hp2 : 0 <= p < 2 ^ 64) by (unfold HS_N in Hp1; lia).
  assert (HTR : TREL segs T n M M (chunk16 n tz)).
  { split; [apply chunk16_recs; assumption|]. split; [|split; [reflexivity | apply mem_grows_refl]].
    intros j Hj. rewrite chunk16_tbyte by assumption. exact (Hrd j Hj). }
  assert (HRR : RREG (hs_regs0 ret T (Z.of_nat n)) regs) by (apply rreg_entry; try assumption; lia).
  destruct (hs_run_sim segs T n M (conj HT0 HT1) Hst p HF fuel _ st' regs M rom Hrun ltac:(cbn [z_pc]; exact Hp2) HRR HTR)
    as (regs' & M' & Hms & HR' & (HRC & Hrd' & Hfr & Hgr) & Hpc' & Hk).
  exists regs', M'. cbn [z_pc] in Hms.
  split; [exact Hms|]. split; [exact Hk|]. split; [exact HRC|]. split; [exact Hrd'|]. split; [exact Hfr | exact Hgr].
Qed.

Lemma hs_words_length : forall n tbl, RECS n tbl -> length (hs_words tbl) = (2 * n)%nat.
Proof.
  intros n tbl [Hl _]. subst n. unfold hs_words. induction tbl as [|rec t IH]; [reflexivity|].
  cbn [map concat length]. rewrite length_app. rewrite IH. cbn. lia.
Qed.

Lemma hs_words_nth : forall tbl i, (i < 2 * length tbl)%nat ->
  nth i (hs_words tbl) 0 = le (firstn 8 (skipn (8 * (i mod 2)) (nth (i / 2) tbl []))).
Proof.
  intros tbl. unfold hs_words. induction tbl as [|rec t IH]; intros i Hi; [cbn in Hi; lia|].
  cbn [map concat]. destruct i as [|[|i']].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn [app nth]. rewrite IH by (cbn [length] in Hi; lia).
    replace (S (S i') mod 2)%nat with (i' mod 2)%nat by (replace (S (S i')) with (i' + 1 * 2)%nat by lia; rewrite Nat.Div0.mod_add; reflexivity).
    replace (S (S i') / 2)%nat with (S (i' / 2)) by (replace (S (S i')) with (i' + 1 * 2)%nat by lia; rewrite Nat.div_add by lia; lia).
    reflexivity.
Qed.

Lemma tole_le : forall bs, bytes_ok bs -> tole (length bs) (le bs) = bs.
Proof.
  induction bs as [|b t IH]; intros Hok; [reflexivity|]. inversion Hok as [|b' t' Hb Ht]; subst.
  pose proof (le_range t Ht) as Rt.
  cbn [length tole le]. f_equal.
  - rewrite Z.land_lor_distr_l. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia.
    rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_mul by lia. rewrite Z.mod_small by lia. apply Z.lor_0_r.
  - rewrite Z.shiftr_lor. rewrite (Z.shiftr_div_pow2 b 8) by lia. rewrite Z.div_small by lia.
    rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by lia. rewrite Z.lor_0_l. apply IH. exact Ht.
Qed.

Lemma hs_word_read : forall segs M T n tbl i,
  RECS n tbl -> 0 <= T -> T + 16 * Z.of_nat n <= 2 ^ 64 ->
  (forall j, 0 <= j < 16 * Z.of_nat n -> rdn segs M (Z_to_bv 64 (T + j)) 1 = Some [Z_to_bv 8 (tbyte tbl j)]) ->
  (i < 2 * n)%nat ->
  rdn segs M (Z_to_bv 64 (T + 8 * Z.of_nat i)) 8 = Some (word_to_le_bytes 8 (Z_to_bv 64 (nth i (hs_words tbl) 0)))
  /\ 0 <= nth i (hs_words tbl) 0 < 2 ^ 64.
Proof.
  intros segs M T n tbl i HR HT0 HT1 Hrd Hi.
  destruct HR as [Hl HF].
  set (r := (i / 2)%nat). set (h := (i mod 2)%nat).
  assert (Hih : i = (2 * r + h)%nat) by (unfold r, h; pose proof (Nat.div_mod i 2 ltac:(lia)); lia).
  assert (Hh : (h < 2)%nat) by (unfold h; apply Nat.mod_upper_bound; lia).
  assert (Hr : (r < n)%nat) by lia.
  destruct (recs_nth n tbl r (conj Hl HF) Hr) as [Lr Br].
  set (rec := nth r tbl []) in *.
  set (bs := firstn 8 (skipn (8 * h) rec)).
  assert (Lbs : length bs = 8%nat) by (unfold bs; rewrite length_firstn, length_skipn, Lr; destruct h as [|[|]]; cbn; lia).
  assert (Bbs : bytes_ok bs) by (unfold bs; apply bytes_ok_firstn, bytes_ok_skipn, Br).
  assert (Ew : nth i (hs_words tbl) 0 = le bs) by (unfold bs, rec, r, h; apply hs_words_nth; lia).
  pose proof (le_range bs Bbs) as Rle. rewrite Lbs in Rle. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64) in Rle.
  rewrite Ew. split; [|exact Rle].
  assert (Etl : tole 8 (le bs) = bs) by (rewrite <- Lbs; apply tole_le; exact Bbs).
  rewrite word_to_le_bytes_w by exact Rle. rewrite Etl.
  assert (Hnw : bv_unsigned (Z_to_bv 64 (T + 8 * Z.of_nat i)) + Z.of_nat 8 <= 2 ^ 64) by (rewrite hs_u64 by lia; lia).
  rewrite <- (map_nth_seq (Z_to_bv 8) bs 0). rewrite Lbs.
  apply (hs_rdn_of_nth segs M 8 _ (fun k => Z_to_bv 8 (nth k bs 0)) Hnw).
  intros k Hk. rewrite hs_u64 by lia.
  replace (T + 8 * Z.of_nat i + Z.of_nat k) with (T + (16 * Z.of_nat r + (8 * Z.of_nat h + Z.of_nat k))) by lia.
  rewrite Hrd by lia. f_equal. f_equal. f_equal.
  unfold tbyte.
  assert (E1 : (16 * Z.of_nat r + (8 * Z.of_nat h + Z.of_nat k)) / 16 = Z.of_nat r).
  { symmetry. apply (Z.div_unique _ 16 (Z.of_nat r) (8 * Z.of_nat h + Z.of_nat k)); lia. }
  assert (E2 : (16 * Z.of_nat r + (8 * Z.of_nat h + Z.of_nat k)) mod 16 = 8 * Z.of_nat h + Z.of_nat k).
  { symmetry. apply (Z.mod_unique _ 16 (Z.of_nat r) (8 * Z.of_nat h + Z.of_nat k)); lia. }
  rewrite E1, E2. rewrite Nat2Z.id. fold rec.
  unfold bs. rewrite nth_firstn_lt by lia. rewrite nth_skipn'. f_equal. lia.
Qed.

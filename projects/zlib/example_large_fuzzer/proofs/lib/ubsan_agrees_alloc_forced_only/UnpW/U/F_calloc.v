(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocBlocks Malloc_iface MallocRep Malloc_fp F_malloc_free.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MallocU Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP RMallocz_iface RCalloc_iface RF_allzerop RF_allzerop_live RF_malloc_spec RF_malloc_top.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import F_memset. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Printf_pieces. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_calloc () := KReplay.lz_vm "#$@fI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI45stdpp9bitvector;definitions2bv00K!sj+7Numbers7BinNums1N02!sD=8positive!sKI3!uA<6option00!sH<4list!sF/!tx4Z00C<9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW1U8F_c!sB$<WithCeiling05CLEAR4CINVC56Stdlib6ZArith6BinInt1Z3add!sC=mul!w@>Z02!sa<6of_nat!sF<2le!t$@1!vH~!vH;2KNC9!tDq3Lib4Exec3evtC:!uIv3Lib5Image5usegs!vV~!vV;:clear_post!v^w6MState2MS!t+w5Frame3mkRC!#45?7Z_to_bv!sLA;bv_unsigned!{F@3!#4=F1K!#4=B2!v1s6Common8PropExec7seg_romK!#82?1!#5l15Logic3and00!w{w3Mem7mem_inv!y'}5munchK!#8?@2!#8_<prod!#:Y-!sF81!t-B1!uV~wmono!#5IwStep8rw_cellsI!u8wCells4cell00K!t/~ell05!#;,<to_na!#8$x!#6s,4zsuf!}9A2!u{~!u{$!zG~3stk!#6V@D!#6V,_in_range!#?C=t!suA:bv_modulusC;!#;v~!#;v19blk_read8!#BR<sub!sC<>pow_pos_nonneg!sk=pow!#7974True00!s_<:pow!t'&I4!sJ&9micromega:ZM!s1';!s_%!vO$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#7T<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA!t[F4!sIE3!wG<8B!um&C!yp@CZ!sT$Checker_soundK!{272eq!#?_3!uJ-bool!#<l>!sF$!#@G82eq!y_8!tt-=!tt0C!{H<4find!|,@3!sD@!z/G5!sJF3!u_:x00C4ELinuxProcessSemantics?!s<2>Riscv!sE+=ov_read_bytes!#Clz2wa!#G'C1!tK{3le8!#Wd+5Lists7ListDef6firstn!sE;5skipn!#>Vw6M!s>$9!s,%Rep5zerosC!xO78eq_ind_r!#JF~Exec6v_addi!#<e@9bv_!#M2&!#[9B1!#>OA!#NM%_obligation_1!#>3Dextract!#NY=N01!{wK6BvBase@le!{j%_to_wor!#YF<9add_assoc!ws86!ws%C3!u<%7tactics<f_equal_help!#8\H!{x|8load_u64!uZ<7add_0!z/u!#Ju'D!#D6'!xq'add!xhA6!sK'!xF95Riscv7Prelude4sext!|=~!|=$9b_add!t8w3Lib8StepFast<sf_!wx$goal!t8~st;sf_evt_stepK!w-@5Instr5instr06!sRHmsize04K!x-Itree02!sSO1!#;IY:fetch!~R$!#?NA2!t0Z8is_ecallI!vrM0!{NBDecodeC:d!s-$_any!y0~st?sf_install!zJ$K!v$Y>machine_result01!v0A3Sem4core00K!sOJ1!~~I9bvmap_setI!#AoY!u@'state!#^_x!wD+7sf_refl!#5#~Exec4v_or!#QF<lorC!wMD5alu64!~pHaluop09!#@d~Exec6alu_or!#5#M:!x<~st8sf_congT!t`N5!sRG;branch_cond02!#wX;4negb!|5I6bv_eqb!v,~!v,,1!yrE2w0!#<X~t<sf_!vb&pc!{n=!v0z7ZBridgeBinr64!#^h+lit!t=~e6zr_lor!t1~!t1%it!#GV75proj1!#T&'4Bool!s'$=negb_true_iff!sb83no!#z;<7eqb_neq!#3e~Exec5v_!#`|>3opp!#5dM!#rj~!#rj$alu_sub!#[KD6!u,N1!u,~!u,$8alu_addi!#63M8!#|5~!#|59;mal0_memset!#^/8or0!{U7>!{U$fals!{V%!#nk;eqb_eq!sF<<lor_eq_0!sl$!#o9~loc=zsuf_extend16!uf83and01!#:';3snd!sC=fst!#X`;tran!#X~87!#Sr%!#TN;sym!#4:<2!w}<2!#5zv!$%O%<!#8=-!#UvH5!}yE7!#cZ5;ZifyClasses;rew_iff_rev!sQB5mkre!vq98!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!|534Znat5Nat2Z8inj_succ!soB7!vB&!sq>9i!#r'&!wYE!w|7!#qI:2!xwD5Psatz06!sOK5!sOK7!sOK!trL!#n5>3Pol!#jD7!v8;!sRO3!zs89F!#6i$!#sT3!~i&!sE$00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma zeros_app : forall a b, zeros a ++ zeros b = zeros (a + b).
Proof. intros a b. unfold zeros. symmetry. apply repeat_app. Qed.

Lemma zeros_length : forall a, length (zeros a) = a.
Proof. intros a. unfold zeros. apply repeat_length. Qed.

(* [comment removed for export] *)
Definition zsuf (bs : list byte) (n k : Z) : Prop :=
  length bs = Z.to_nat n /\ skipn (Z.to_nat k) bs = zeros (Z.to_nat (n - k)).

Lemma zsuf_init : forall bs n, length bs = Z.to_nat n -> 0 <= n -> zsuf bs n n.
Proof. intros bs n L Hn. split; [exact L|]. rewrite Z.sub_diag. cbn. rewrite <- L. apply skipn_all. Qed.

Lemma zsuf_all : forall bs n, zsuf bs n 0 -> bs = zeros (Z.to_nat n).
Proof. intros bs n [L Z0]. cbn in Z0. rewrite Z.sub_0_r in Z0. exact Z0. Qed.

(* [comment removed for export] *)
Lemma zsuf_extend16 : forall bs n k, zsuf bs n k -> 16 <= k <= n ->
  firstn 8 (skipn (Z.to_nat (k - 16)) bs) = zeros 8 -> firstn 8 (skipn (Z.to_nat (k - 8)) bs) = zeros 8 ->
  zsuf bs n (k - 16).
Proof.
  intros bs n k [L Zs] Hk H1 H2. split; [exact L|].
  rewrite <- (firstn_skipn 8 (skipn (Z.to_nat (k - 16)) bs)). rewrite H1, skipn_skipn.
  replace (8 + Z.to_nat (k - 16))%nat with (Z.to_nat (k - 8)) by lia.
  rewrite <- (firstn_skipn 8 (skipn (Z.to_nat (k - 8)) bs)). rewrite H2, skipn_skipn.
  replace (8 + Z.to_nat (k - 8))%nat with (Z.to_nat k) by lia.
  rewrite Zs, !zeros_app. f_equal. lia.
Qed.

(* [comment removed for export] *)
Lemma zsuf_set : forall bs n o i, zsuf bs n (o + i) -> 0 <= o -> 0 <= i -> o + i <= n ->
  zsuf (firstn (Z.to_nat o) bs ++ zeros (Z.to_nat i) ++ skipn (Z.to_nat (o + i)) bs) n o.
Proof.
  intros bs n o i [L Zs] Ho Hi Hn. split.
  - rewrite !length_app, length_firstn, zeros_length, length_skipn. lia.
  - rewrite skipn_app, length_firstn. rewrite (skipn_all2 (firstn (Z.to_nat o) bs)) by (rewrite length_firstn; lia).
    replace (Z.to_nat o - Nat.min (Z.to_nat o) (length bs))%nat with 0%nat by lia. rewrite skipn_O. cbn [app].
    rewrite Zs, zeros_app. f_equal. lia.
Qed.

Lemma le8_zero : le8 (Z_to_bv 64 0) = zeros 8.
Proof. vm_compute. reflexivity. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* [comment removed for export] *)
Lemma shl52_shr52 : forall x, 0 <= x < 2^64 -> bv_unsigned (Z_to_bv 64 (x ≪ 52)) ≫ 52 = x mod 4096.
Proof.
  intros x Hx. rewrite unsigned_lit_wrap, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^64) with (2^12 * 2^52). rewrite Z.mul_mod_distr_r by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

Lemma land_page : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709547520 = x - x mod 4096.
Proof.
  intros x Hx. rewrite RF_allzerop.land_hi52 by lia.
  rewrite (Z.mod_small (x / 4096)) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  pose proof (Z.div_mod x 4096 ltac:(lia)). lia.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_bytes : forall (m : mem) A n bs, rw_cells usegs m A [CB (Z.to_nat n) bs] ->
  bytes_at usegs m A bs /\ length bs = Z.to_nat n /\ wr_at usegs m A (Z.of_nat (Z.to_nat n)).
Proof.
  intros m A n bs [[[L _] B] W]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  cbn [cells_size csize] in W. rewrite Nat.add_0_r in W. cbn [cell_wf] in L. auto.
Qed.

Lemma blk_sub : forall (m : mem) A n bs o N, rw_cells usegs m A [CB (Z.to_nat n) bs] -> 0 <= o -> 0 <= N -> o + N <= n ->
  rw_cells usegs m (A + o) [CB (Z.to_nat N) (firstn (Z.to_nat N) (skipn (Z.to_nat o) bs))].
Proof.
  intros m A n bs o N H Ho HN Hn. destruct (blk_bytes _ _ _ _ H) as (B & L & W).
  rewrite <- (firstn_skipn (Z.to_nat o) bs) in B. apply bytes_at_app in B. destruct B as [_ B].
  rewrite length_firstn in B. replace (Nat.min (Z.to_nat o) (length bs)) with (Z.to_nat o) in B by lia. rewrite Z2Nat.id in B by lia.
  rewrite <- (firstn_skipn (Z.to_nat N) (skipn (Z.to_nat o) bs)) in B. apply bytes_at_app in B. destruct B as [B _].
  apply rw_cells_of_bytes.
  - cbn. split; [|exact I]. rewrite length_firstn, length_skipn. lia.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. eapply wr_at_sub; [exact W| lia| lia].
Qed.

Lemma blk_set : forall (m m' : mem) A n bs o N xs,
  rw_cells usegs m A [CB (Z.to_nat n) bs] -> 0 <= o -> 0 <= N -> o + N <= n ->
  munch [(A + o, A + o + N)] m m' -> wmono usegs m m' ->
  rw_cells usegs m' (A + o) [CB (Z.to_nat N) xs] ->
  rw_cells usegs m' A [CB (Z.to_nat n) (firstn (Z.to_nat o) bs ++ xs ++ skipn (Z.to_nat (o + N)) bs)].
Proof.
  intros m m' A n bs o N xs H Ho HN Hn MU WM H'. destruct (blk_bytes _ _ _ _ H) as (B & L & W). destruct (blk_bytes _ _ _ _ H') as (B' & L' & W').
  pose proof (bytes_at_bound _ _ _ _ B) as BB.
  rewrite <- (firstn_skipn (Z.to_nat o) bs) in B. apply bytes_at_app in B. destruct B as [B1 B23].
  rewrite length_firstn in B23. replace (Nat.min (Z.to_nat o) (length bs)) with (Z.to_nat o) in B23 by lia. rewrite Z2Nat.id in B23 by lia.
  rewrite <- (firstn_skipn (Z.to_nat N) (skipn (Z.to_nat o) bs)) in B23. apply bytes_at_app in B23. destruct B23 as [_ B3].
  rewrite length_firstn, length_skipn, skipn_skipn in B3.
  replace (Nat.min (Z.to_nat N) (length bs - Z.to_nat o)) with (Z.to_nat N) in B3 by lia. rewrite Z2Nat.id in B3 by lia.
  replace (Z.to_nat N + Z.to_nat o)%nat with (Z.to_nat (o + N)) in B3 by lia.
  apply rw_cells_of_bytes.
  - cbn. split; [|exact I]. rewrite !length_app, length_firstn, length_skipn. lia.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply bytes_at_app. split.
    + eapply bytes_at_transport; [exact B1| exact MU|]. cbn. rewrite length_firstn. split; [left; lia| exact I].
    + rewrite length_firstn. replace (Nat.min (Z.to_nat o) (length bs)) with (Z.to_nat o) by lia. rewrite Z2Nat.id by lia.
      apply bytes_at_app. split; [exact B'|]. rewrite L', Z2Nat.id by lia.
      eapply bytes_at_transport; [exact B3| exact MU|]. cbn. split; [right; lia| exact I].
  - cbn [cells_size csize]. rewrite Nat.add_0_r. eapply wr_at_transport; [exact W| exact WM].
Qed.

Lemma blk_read8 : forall (m : mem) A n bs o, rw_cells usegs m A [CB (Z.to_nat n) bs] -> 0 <= o -> o + 8 <= n ->
  exists z, 0 <= z < 2^64 /\ ov_read_bytes usegs m (wa (A + o)) 8 = Some (le8 (Z_to_bv 64 z))
            /\ (z = 0 -> firstn 8 (skipn (Z.to_nat o) bs) = zeros 8).
Proof.
  intros m A n bs o H Ho Hn. destruct (blk_bytes _ _ _ _ H) as (B & L & W).
  pose proof (bytes_at_read usegs m A bs o 8 B ltac:(lia) ltac:(lia)) as RD.
  destruct (le8_of_bytes (firstn 8 (skipn (Z.to_nat o) bs))) as (z & Hz & E). { rewrite length_firstn, length_skipn. lia. }
  exists z. split; [exact Hz|]. split; [rewrite E; exact RD|]. intros ->. rewrite <- E. apply le8_zero.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section CLEAR.
Variables (gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rav s0v s1v sp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (A n lo : Z) (fj : list byte).
Hypothesis A0 : 0 < A.
Hypothesis ALO : A + n <= lo.
Hypothesis LO : lo <= bv_unsigned sp + -32.
Hypothesis N32 : 0 < n < 2^32.

Definition clear_post : machine_state -> Prop := fun ms' =>
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (Z_to_bv 64 A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rav) fc None m' (seg_rom usegs)
    /\ munch [(A, A + n)] m0 m' /\ wmono usegs m0 m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' A [CB (Z.to_nat n) (zeros (Z.to_nat n))] /\ stk usegs m' lo (bv_unsigned sp).

(* [comment removed for export] *)
Definition CINV (m : mem) (bs : list byte) (k : Z) : Prop :=
  mem_inv usegs m /\ munch [(A, A + n)] m0 m /\ wmono usegs m0 m
  /\ rw_cells usegs m A [CB (Z.to_nat n) bs] /\ zsuf bs n k /\ 0 <= k <= n
  /\ rw_cells usegs m (bv_unsigned sp + -32) [CB 8 fj; C8 s1v; C8 s0v; C8 rav] /\ stk usegs m lo (bv_unsigned sp + -32).

Lemma cinv_memset : forall m m' bs o i, CINV m bs (o + i) -> 0 <= o -> 0 <= i ->
  munch [(A + o, A + o + i)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  rw_cells usegs m' (A + o) [CB (Z.to_nat i) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat i))] ->
  CINV m' (firstn (Z.to_nat o) bs ++ zeros (Z.to_nat i) ++ skipn (Z.to_nat (o + i)) bs) o.
Proof.
  intros m m' bs o i (MI & MU & WM & BLK & ZS & K & FR & ST) Ho Hi MU' WM' MI' BLK'.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  split; [exact MI'|].
  split. { eapply munch_trans; [exact MU|]. eapply munch_weaken; [|exact MU']. intros x Hx. cbn in Hx |- *. split; [lia| exact I]. }
  split; [eapply wmono_trans; eassumption|].
  split. { eapply (blk_set m m' A n bs o i); try eassumption; lia. }
  split; [apply zsuf_set; [exact ZS| lia| lia| lia]|].
  split; [lia|].
  split. { eapply rw_cells_transport; [exact FR| exact MU'| exact WM'|]. cbn. split; [right; lia| exact I]. }
  eapply stk_transport_disjoint; [exact ST| exact MU'| exact WM'|]. cbn. split; [right; lia| exact I].
Qed.

(* [comment removed for export] *)
Lemma calloc_tail : forall (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) bs k,
  CINV m bs k ->
  evt usegs clear_post
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 A) (Z_to_bv 64 k) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x23984) fc None m (seg_rom usegs)).
Proof.
  intros until k. intros INV. pose proof INV as (MI & MU & WM & BLK & ZS & K & FR & ST).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  do 7 step. release_frame FR ST (bv_unsigned sp). step.
  pose proof (blk_sub m A n bs 0 k BLK ltac:(lia) ltac:(lia) ltac:(lia)) as SUB. rewrite Z.add_0_r in SUB.
  eapply evt_cut.
  { eapply (memset_callZ) with (D := A) (C := 0) (N := k); [exact SUB| exact MI| lia| lia| lia| lia]. }
  intros ms' (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m4 & -> & MU4 & WM4 & MI4 & BLK4).
  apply evt_done. unfold clear_post.
  exists y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, m4. split; [reflexivity|].
  assert (SUBM : sub_fp [(A, A + k)] [(A, A + n)]) by (intros x Hx; cbn in Hx |- *; split; [lia| exact I]).
  split; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUBM| exact MU4]]|].
  split; [eapply wmono_trans; eassumption|]. split; [exact MI4|].
  split.
  { pose proof (blk_set m m4 A n bs 0 k _ BLK ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Z.add_0_r; exact MU4) WM4 ltac:(rewrite Z.add_0_r; exact BLK4)) as SET.
    pose proof (zsuf_set bs n 0 k ltac:(rewrite Z.add_0_l; exact ZS) ltac:(lia) ltac:(lia) ltac:(lia)) as ZS'.
    apply zsuf_all in ZS'. change (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat k)) with (zeros (Z.to_nat k)) in SET. rewrite ZS' in SET. exact SET. }
  eapply stk_transport_disjoint; [exact ST| exact MU4| exact WM4|]. cbn. split; [right; lia| exact I].
Qed.
(* [comment removed for export] *)
Definition KN (o : Z) : Prop :=
  forall (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) bs', CINV m' bs' o -> 4096 <= o ->
    evt usegs clear_post
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 A) (Z_to_bv 64 o) (Z_to_bv 64 (A + o)) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x23944) fc None m' (seg_rom usegs)).

(* [comment removed for export] *)
Lemma mal0_after : forall pc, pc = 0x23938 \/ pc = 0x23978 \/ pc = 0x2391c ->
  forall (ra' t0 t1 t2 s1x a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) bs o,
  CINV m bs o -> KN o ->
  evt usegs clear_post
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 A) s1x (Z_to_bv 64 (A + o)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 pc) fc None m (seg_rom usegs)).
Proof.
  intros pc Hpc. intros until o. intros INV HKN. pose proof INV as (MI & MU & WM & BLK & ZS & K & FR & ST).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  assert (AR : 0 <= A < 2^64) by lia.
  assert (TAILK : forall (ra'' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
            evt usegs clear_post
              (MS (mkR ra'' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp u0 u1 u2 (Z_to_bv 64 A) (Z_to_bv 64 o) b0 b1 b2 b3 b4 b5 b6 b7
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) F (Z_to_bv 64 0x23984) fc None m (seg_rom usegs)))
    by (intros; eapply calloc_tail; exact INV).
  destruct Hpc as [-> | [-> | ->]].
  - step. rewrite (unsigned_lit A) by lia. replace (A + o + - A) with o by lia.
    step. rewrite (unsigned_lit o) by lia. step. if_cases C; zify_cond C.
    + apply TAILK.
    + unfold KN in HKN. eapply HKN; [exact INV|].
      rewrite Z.shiftr_div_pow2 in C by lia. change (2^12) with 4096 in C.
      destruct (Z.lt_ge_cases o 4096) as [L|G]; [exfalso; apply C; apply Z.div_small; lia| exact G].
  - step. rewrite (unsigned_lit A) by lia. replace (A + o + - A) with o by lia.
    step. rewrite (unsigned_lit o) by lia. step. if_cases C; zify_cond C.
    + unfold KN in HKN. eapply HKN; [exact INV|].
      rewrite Z.shiftr_div_pow2 in C by lia. change (2^12) with 4096 in C.
      destruct (Z.lt_ge_cases o 4096) as [L|G]; [exfalso; apply C; apply Z.div_small; lia| exact G].
    + apply TAILK.
  - step. rewrite (unsigned_lit A) by lia. replace (A + o + - A) with o by lia.
    step. rewrite (unsigned_lit o) by lia. step. if_cases C; zify_cond C.
    + unfold KN in HKN. eapply HKN; [exact INV|].
      rewrite Z.shiftr_div_pow2 in C by lia. change (2^12) with 4096 in C.
      destruct (Z.lt_ge_cases o 4096) as [L|G]; [exfalso; apply C; apply Z.div_small; lia| exact G].
    + step. apply TAILK.
Qed.

(* [comment removed for export] *)
Lemma mal0_memset : forall pc, pc = 0x23934 \/ pc = 0x23974 ->
  forall (ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) bs o i,
  CINV m bs (o + i) -> 0 <= o -> 0 <= i -> KN o ->
  evt usegs clear_post
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 A) s1x (Z_to_bv 64 (A + o)) (Z_to_bv 64 0) (Z_to_bv 64 i) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 pc) fc None m (seg_rom usegs)).
Proof.
  intros pc Hpc. intros until i. intros INV Ho Hi HKN. pose proof INV as (MI & MU & WM & BLK & ZS & K & FR & ST).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (blk_sub m A n bs o i BLK Ho Hi ltac:(lia)) as SUB.
  destruct Hpc as [-> | ->].
  - step.
    eapply evt_cut.
    { eapply (memset_callZ) with (D := A + o) (C := 0) (N := i); [exact SUB| exact MI| lia| lia| lia| lia]. }
    intros ms' (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m4 & -> & MU4 & WM4 & MI4 & BLK4).
    replace (ret_pc (Z_to_bv 64 0x23938)) with (Z_to_bv 64 0x23938) by (symmetry; rpc).
    eapply (mal0_after 0x23938); [left; reflexivity| | exact HKN].
    eapply cinv_memset; eassumption.
  - step.
    eapply evt_cut.
    { eapply (memset_callZ) with (D := A + o) (C := 0) (N := i); [exact SUB| exact MI| lia| lia| lia| lia]. }
    intros ms' (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m4 & -> & MU4 & WM4 & MI4 & BLK4).
    replace (ret_pc (Z_to_bv 64 0x23978)) with (Z_to_bv 64 0x23978) by (symmetry; rpc).
    eapply (mal0_after 0x23978); [right; left; reflexivity| | exact HKN].
    eapply cinv_memset; eassumption.
Qed.
(* [comment removed for export] *)
Lemma mal0_scan : forall (j : nat) (ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) bs o,
  CINV m bs (o + 16 * (Z.of_nat j + 1)) -> 0 <= o -> 16 * (Z.of_nat j + 1) <= 4096 -> KN o ->
  evt usegs clear_post
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 A) s1x
             (Z_to_bv 64 (A + o + 16 * (Z.of_nat j + 1))) (Z_to_bv 64 (A + o)) (Z_to_bv 64 (16 * (Z.of_nat j + 1))) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x23950) fc None m (seg_rom usegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_calloc ()) [] "#0_5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2g0000S10g000OQ!s-$10S11g001SS12g0021S13Q!s%1g002VS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%Lg003;S1<Q11Q12Q16!t-%=O1pB1!tw$>g003]S1?Q1=O1S1@g004=S1Ag004[S1Bf2f1g006SS1Cf0g0070S1Dg007MS1EQ!tp%FQ1Cg007kS1GfAO1Q1EQ!uC$2!s$$3g008KS1Hg008gS1If1O2S1JQ1HQ1DQ!se$Q1GfC!s`1!s2$!vH3Q19O1!s$/S1KO2g009ES1Lf3O1g00;;S1Mg00<XS1Ng00>=S1Og00@;S1Pg00AYS1QfDg00C7S1RQ1:!u7%C]S1SQ1:p,2spO2S1Tg00DGS1UQ18O!u'$VO2S1Wp,2gpp,2tpfCfBfAQ!sk$p,1AO2S1Xf@Q!s|'Q1Cp,1Af4O2S1Y!ue0E!ue1S1Z!ul%!s`%Y!s1,ZO2f?f>f=f<f;p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f:f9f8f7OOp,1F!s}'E!z@2DeS1[!s4$!s+/!s/%!s%%6!wA3\O1S1]!s2%^O1S1_!sB,`O2S1ap,2fcg00EJS1bQ1;O1S1cf6g00ElS1dQ1NO1O7O3!zO%!s+5i201opB1120i212bs!s2$1i221m!s1$2i232t6!s2$3i242t5!s2$4i252t4!s2$5i262t3!s2$6i272a7!s2$7i282a!sb%8i292a!sb%9i2:2a!sb%:i2;2a!sb%;i2<3s1x!s3$<i2=2t2!s2$=i2>2t1!s2$>i2?2t0!s2$?i2@3ra'!s3$@S1ei2A1jpB012A!}}MQ1>Q1@Q1AQ!}F%Q1Cf0!ya/g00GTS1f!yg3gO2O3Q!|w&gQ1KO2Q!|3%f3Q1Bf6f5Q1Cf4Q!sP%g00H3S1hg00HNS1iQ1Nf7O2S1jQ!s;$InS1kg00KNS1lg00KnS1m!te$!{]$ng00LNS1o!s9%p,1A!{d&p,1nO2O4g00LnS1pQ1nO1O3S1qp,2m0f7O3S1r!t3%MNS1sQ1N!s@-t!s@%NnS1u!tb$!t%%lg00PPS1vg00R1S1wg00SRS1x!t=$1f6O2Q1pQ1vO1O3O4S1y!sn%T2S1zf6p,1nQ1Cf5!ut$S1{O3Q1h!s%$HQ1IQ1{O2!s1${!u5&2!sB$!tP%Q1VQ1lQ1vQ!tE$UWS1|Q!s%9f!{u%}O1S1~O1S20!|2+21p,2fjO2!sr%g00V6S22!}k$vO1!t0&!s7%0!s72ra!s7$!uV+!s$$S23!w+$WWS24!vI&2loQ1VO4O2S25!#78%!uC$MQ1NQ1OQ1PQ1QfFQ!#5,/EfDfCQ1XfB!#4y36O2S26!yJ%!#4R&2!s;$7!sR'gO2S28fAf@!#4g$!#4cW<f;f:f9!#4c&!#3Q$Q1cf8Q!#3?,f0Q!zh%9O2S29!wj$kQ!yp':O3S2:!s;$!yk,!s;$;!x<,:!yf&!x=%Q!yW+9!yW22<!sZ$zf9!yR'8!ua&=!yR22=!yR%2=!yR5:Q1VQ23O4Q!wi%:!wi1>!wi/!uB0;O3S2?!uB2!s;$@!t+,;!uB::!uB3A!uB&:!uB'9!uB&B!uB3B!uB&B!uB5;!uB2;!uB1C!z';J!z'1IfHfGQ1XfF!z'4:O2S2D!z'2DO2S2EQ28!ze%fBfA!yxX!z\&!yx5<!yx3!wL,=O3S2F!wL2>O3S2G!v6,>!wL:=!wL3H!wL&=!wL'<!wL&I!wL3I!wL&I!wL5>!wL2>!wL1J!yf0!u',?O3S2K!sm,?!u':>!u'3L!u'&>!u''=!u'&M!u'3M!u'&M!u'5?!u'2?!u'1N!yO9N!yO1MfLfKQ1XfJ!yO4>O2S2O!yO2OO2S2PQ28!z1%fFfE!yOX!z3&!yO5@!yO3!w5,AO3S2Q!uw,B!w5:A!w53R!w5&A!w5'@!w5&S!w53S!w5&S!w55B!w52B!w51T!y8-!sV$C!tl:B!tl3U!tl&B!tl'A!tl&V!tl3V!tl&V!tl5C!tl2C!tl1W!xy7R!xy1QfPfOQ1XfN!xy4BO2S2X!xy2XO2S2YQ28!y[%fJfI!xyX!y]&!xy5D!xy3!u`$E!vv:D!vv3Z!vv&E!vv'!#5[$S2[!vv3[!vv&[!vv5F!vv2F!vv1\!sT+zfF!t6'E!t6&]!t63]!t6&]!t65G!t62G!t61^!x+5V!x+1UfTfSQ1XfR!x+4FO2S2_!x+2_O2S2`Q28!xf%fNfM!x+X!xh&!x+5H!x+3zfH!v@'G!#GV%!v=01CfH!vX&a!vG&a!vG5J!vG2J!vG1b!sR&!s{-I!s{&c!s{&c!s{5K!s{2K!s{1d!wB3Z!wB1YfXfWQ1XfV!wB4JO2S2e!wB2eO2S2fQ28!w|%fRfQ!wBX!w~&!wB5L!wB3!v,-K!v,&g!v,&g!v,5N!v,2N!v,1h!sP,O!sP'S2i!sS&O!sS,S2j!vX3^!vX1]f\f[Q1XfZ!vX4NO2S2k!vX2kO2S2lQ28!w:%fVfU!vXX!w<&!vX5P!#3z7Q!u],m!u]&R!u]/ng00Y5!#XF,2o!w:-TO2g00YhS2pQ1Tg00ZDQ1:!#Pq%2qg00ZmS2rfT!#OP&fSg00\dS2sQ1CfRQ1FO2!s'$f>g00]AS2t!#V{&!#^/$2u!s6$8O1S2vO2S2wQ2pQ1IQ2uO2S2x!#4/&vO2!s?%g00]iS2yQ2u!s<$S2zO2!#V4-S2{!s['!si$|g00^FS2}g00^bS2~!s`%f1O3pB0000i2B2HapB012BS30Q2|Q2}!si'!t'/!sF$1Q2tQ!u+&9O1S32O2S33Q!ty+32!ty'Q!tt%!sH%4O2S35!tw036!t:&!tb%32!tb,!t\'7!t\034!t\38Q1AQ1pg00_FS39O1Q1?Q39O1g00`2S3:Q1Af1O2S3;g00`PS3<Q1A!sE%nS3=g00aRS3>!s;'b=S3?g00b\S3@Q3@g00c<S3Ag00c\S3BQ!sQ&Q3?Q!sG$Q!sB$d@S3CQ1!s1$kS3D!td$IO2S3Eg00eNS3Fg00f5S3G!sA$!v'$HO4g00fXS3IO7S3JQ1bQ3@O1Q!t59Q!t0$Q3EQ!ss$g8S3K!tA%g[S3L!sB$HQ!tJ&FO2S3MO3S3NQ!s-%OO4Q3IO7O8g00h>!t0,AO2S3Pg00h`f0f2g00iRS3Qg00ilS3Rg00jLS3SO2S3Tg00jlS3UQ!s>$kFf0f2O2Q3SO3dg00l2!uo%f!#=^$3Vi2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$Ei2F4__x1!xl$F!sr$HQ1If0O2S3W!zQ'!|i$1!uZ&X!s-&Y!y00Ff0fWfUO2i2G7__arith!t1$Gi2H7__sat33!s7$Hi2I!s7&4!s7$Ii2J!s7&5!s7$Ji2K!s7&6!s7$KQ2wQ2{Q30Q31Q33Q36Q37Q38p-0!#[E$Q1pQ!zK2lQS3Z!wj$!zQ$!{y$[f!s@$oS3\!wR$O4S3]Q!z`&Q3=!z':mMS3^!sB:n1S3_!sB7f4O6!yoBNQ3FQ!z_&!#4N%2S3`!yN&S3aO7S3b!zdJ!zN%O!zN'EQ16O1S3cO2S3dO3!t9$!t%'O8Q3PQ3V!y<%!y0%!y#%!xw%i2L4__x2!s4$Li2M4__p!y;%M!w:-hf!#]J$Cf0!y'&ef!#7P$3f!s?%Q3YQ3cO2f2!yD1!s+$L!s+$Mf0!#<_+W!sn&gO2p,1nfWf;O!y<%G!yS%!yH%!y=%!y2%!|m$nUS3h!te+Q1hQ3WQ2pf0Q34!t_%i!s;$UQ1<Q1@O1S3jg00noS3kQ1NfUg0104S3l!#<@%!{Z&S!#9E+O2O1Q21O4g011OS3mQ1@g0121S3n!#<`$!|C%o!x3%pO3!t<$Af0Q1IO3S3q!s6$@g013MS3rQ1=Q21g013lS3sQ1=Q1x!tD&T!tD,S3tO1fUO3O3g014JQ21O1S3u!#i9&O2O2i2N1z!wb$NO2Q!u}/!uk+3jQ!u^%VQ!uY,3t!uJ+Q!t~%!tq&Q!tl'Q!tg2U!v,-1fVO3O3Q!tZ1!tU%!#@W2d!#@W0cfbfaQ1Xf`!#@W3TO2S3v!w7&!sD&3v!s1+!v1%wf_f^!#AE$!#@_WZ!#AG$!#@_4V!#@_2!vd:XQ!y?3V!y?6!vsG3g!uJ&xO1fX!vo6!#Ho&JQ2pf1!{4+y!ta3Y!xG/x!tR-m!tJ$!za'1O2!z^%z!z^+1!z^&{!xkBX!xk0Y!tz4!xc3h!xc1gfffeQ1Xfd!xc4XO2S3|!xc2|O2Q3w!yB%f`f_!xXX!y<&!xX5Z!#Ik9f3O2S3}Q2pf3!w3+~!w33\!xn4Z!xn8!wB14!wB&40!wB+4!wB%41!wBB[!~p-42O1f\!wE6!tr1]!tr-4!tc=5!tc'3!tc+5!tc&4!tcB\!y#0]!t`2!x}3l!x}1kfjfiQ1Xfh!x}4\O2S45!x}145!x}%!y\$fdfc!x}X!ya&!x}5^!x}2!vg/_!x[4]!x[F7O2S46!vy%7!vy+8!vy&8!vyB_!xY&9!v|'`!v|32rfa!#Lq'`Q2sQ49!#<X$!#Ac;!#A]5Q3;!#A4AQ!#GLOQ3K!#@g&dO3S4:!#?VI!s[$!#EE,3X!uB$S4;!#E;3dfbO2!#>P@!#D\SQ!#D3CQ!#BeP4:Q!#BRS!#BJ$!#BB2!#B#'4;!#B#Od!yX&<!#B#%dfH!#B#D!#>{Ab!{p4`!{p%3c!#;=Q1Cfa!sa,S4=O1fb!#?5;!#@dCc!#5B-=!tXSb!u;-1fc!#@dKq!#5$0pfofnQ1Xfm!#5$3aO2S4>!#5$1>!#5$$l!#5a$fh!#5$W!#5f%!#5$4c!#@YIe!xB4c!xBZ4<!x;&?O1fe!#@Y9!#@G4f!x&/?!t@-zO3Q!#?{Ce!x&0f!#?{Cu!wz1tfsfrQ1Xfq!wz4eO2S4@!wz2@!wz%!xY$fmfl!wzX!x^&!wz5g!#9|2!#?_3i!wt4g!wt740O3Q!#?;Ch!}8/AO1fi!#?;Cj!ws/A!t?-3O3Q!#>oCi!ws0j!#>oAy!wq1xfwfvQ1Xfu!wq4iO2S4B!wq2B!wq%!xP$fqfp!wqX!xU&!wq5k!#>o=l!wk4j!wk87O3Q!#>HCl!vR0m!vR2g0166S4CQ1;g016TS4D!v<4lO2S4E!#8]%!s'$Gg018;S4HQ12!$;|,!#dM$4IO1S4JO1S4Kg018cS4LQ4K!$@m3[!s%7!si&M!$38%4NO1S4OO1S4PO1S4Q!s>'RO1S4Sg019FS4TQ4KQ4SO2O3S4UO2S4VO2Q1;!v8$<!$<t$4W!#Tg$Q4W!w+&of0!#BW+;g01:9S4XQ1:g01:bS4Y!s1%;@S4Zf0O1O4S4[O2S4\Q1ci2O1xn10112O00021012100!sr%!#CH%GO2S4]O2S4^O3i2P1bpB012PS4_Q!w8$!w0,4FQ4V!z;$4_g01<@S4`Q!w:$Q1U!$EL$4a!#D3&!sW$EQ1IO2!sb'a!$:n$1<cS4b!sI&!x+&mO2S4c!#ca$4dQ1AQ3UQ!v+5pQ3o!ym&\Q1c!uQBHO2S4eO2S4fO3!#:{$S4g!uL$AQ4cQ4gQ4b!{7,o!u`+!{:-m!zW%!}'%S4hO2S4i!wX&j!{v%f0!tl+!sg/fnO2S4jO2S4k!sW$S4l!tU&0g01=?S4mQ10!tN/4iO3!t[24cO2S4nO3Q21Q21Q4!uV%0Q3j!|&%S4o!sY'O2S4pQ4pQ4iQ4nQ3QQ1;Q4o!sN'qQ4pO2!sh$A!vC+O1S4rQ4rQ4hQ4c!sZ$AQ1;!#4Z%4rO2S4s!#H9?!#E=@!#`ZEH!#Gu&!s5%`!#g~$4t!s-$!yG$=\S4u!sU-`O3S4v!#EG%!#EEF!tw&!zW'f0Q3Y!zV$f0f1O2S4wO3!#E?-f0frp,1A!#HQBO8O8!vR$!}[$2S4xO8!#M9+4]O1S4yO2S4zf?O6!#6=%4z!x_,n!y0$O3!zG'!sa+eO1S4{O2!y|&!{q-f0!{c;S4|!{f0!|[$}O2S4~!z7'!~1&4e!#4#%4W!sX%f0O2S50Q!sP+PQ3QQ4WQ4fO2Q4X!zI$Y!s+$ZQ4{O!#aW$>CS51!tz$O6Q4lf0O6i2Q1!vG%QQ4dg01?dS52Q4c!sJ$!~O$Q4!#BZ$S53!~r$f0O!#iv$Q!#7{,S!t:$GO2!#3y%g01@ES54!#43'6g01B3S55!sO%g01BXS56Q4K!s7$UO3S57O3S58g01CCS59Q4GQ4K!sA$!wR%4Wg01DmS5:Q1NfnQ58Q21!w'$[!uz$1S5;O5S5<!vt0!u0$=O2S5>O3e!vc&5<Q5>Q4WeS5?!zq$FWS5@!#>#&Qf}!#=|0|f{fzQ1Xfy!ui&53O2S5A!}m$w!#>C$fuft!#=dW!#>H%!#=d4o!#=d&Q4LQ12!#xk$5BQ1E!#:w&3!#;C33!sA-!sJ/!$QD,4RO1O1S5C!#;=%5DO1S5EO!$QM05F!s71O1S5GQ4TQ5BQ5GO2O3S5Hg01H@S5Ig01HlS5JQ3S!tz'!t?%!#<h$5KO1S5L!u/&4IO1S5MO1S5N!sw$!s?$!t>$!s|$OQ4L!s;&13Q5K!si%P!sQ-D!sQ'QQ4UO5S5R!sS$5O1S5SQ1Pg01IXS5TQ1;Q!s+@g01JE!#=a$5U!|h&pO2Q5U!#=X&fvO2S5V!s8/zO2S5W!sm'!s]&!xO$!s`&S5X!sS'!yZ$O2S5Y!tK1!s\-3!s\+Z!zv&4nO2!sO43s11!sP+[O4!t]+}O2S5\!uX7!uH't!s^+]!s8&yO2S5^!t[69!sQ+_!t/+|O2S5`!u6<5!sY+aQ4!sz3fr!sD+bO4!u+$1c!wZ=!s\'u!s\+c!v2&1XO2S5d!tN68!sR+e!w<-t!w<$f!u+<4!s\+g!t0&3wO2S5h!tY3s!sO+i!w;,Q1WO2S5j!u:>!~i$!sb+k!s^&5A!xI90!sP+l!w>+{O2S5m!t'<6!sY+n!sW&!u7$o!u73q!sN+p!wH%O4!$]W7[Q!$\g+O2S5q!#464O7S5rQ3QQ!$d<$5BO1S5sO1S5tQ3mQ5sQ5HO2S5uO2Q3UQ5tg01K2S5vQ1NQ1aO2Q5uO3dS5wQ3QQ3Rg01L4S5xO2S5yQ!$#4%1LTS5zQ5HO1Q5x!sU${!tB'mg01MTS5|Q1AO2S5}O1S5~!tJ$}Q1oQ!s?$Q5RQ5SO4O2S60!tX&~g01N@S61!s~%60O3dS62g01O1S63!tn$!uZ%foQ!#:B$5AQ57!#CN$5;Q4]!#35$P^S64!tW%QfS65Q1>O2S66Q1oQ!s4$g01ROS67g01S8S68Q5L!wU$Of0!{^=!s+%pQ5o!#3o$5mQ5XO4Q!#3=+!~z+kO2Q!~^%S69!xQ&~O2S6:!ss1cQ5WQ5_O4S6;Q!~~,aQ5^Q!{1%!}BD!#5M%S6<Q5dQ!|m$!|`,gQ5hQ5]!tW%=Q!{r3!{W'!#KS+!#P|$S6!vN$?O2Q5lO4S6@Q!#3b+!{/'xO2S6AQ!#39&S6BO4O5!zt$!wb%1a!#<v&SO2S6CO3S6D!zn'O5fpO4!#^]%OQ64g01ShS6EQ5rO2S6Ff0g01ToS6GQ6FO1O;!#BD&DQ5AQ4HQ4KQ!#Pl5[Q4P!#;R'6HO1S6IQ!#P5$6IO2O3S6JO2S6K!#P5'!#M#5!#P,&!#L~F;O2S6LO2S6M!#Cl&S6N!#OL253Q6KO2O2Q6NQ4`!#C4$Q1U!$&G$6O!#OG/cQ3c!#OG$53Q6OO2!#FI$!sD&j!#Yl$6PQ!#O7:q!#O7O<O2S6QO2S6R!#O7&!#O$/p!#O$6n!#W<-S6!xO$T!#O$9!#^^4oO2S6U!sd&!#O,$6V!#Gt+!#O$0pQ6T!#O$'!t['6PO2S6W!#O$1!#Nt'pO2S6XQ6XQ6TQ6WQ3QQ4qQ6XO2S6Y!#Nk+!#Nc$6SQ6PQ!#NO~!#NO-4tQ3dO3O3Q!#N<'4v!s9%!#N9^4;!#Ui%w!vu%!#N82s!#N8K!#N,06LO1S6ZO2S6[f3!#N,'6[!wd,W!#N,96QO1S6\!#N,-!#Mb1=O2S6]O2S6^!#Mb16Q!}T,50Q!sF+!#MX&6R!#MX46\O1O4Q51!tH$O6Q6V!#Lt-CQ6>!|\$!#M1<5AO2!}^'54!}k+6!#9c,!#Lz&6JO3S6_O3S6`Q59Q5AQ4K!s<$!#Lu&Q!#Lp$oQ6`!#:=$O5S6a!uv0:O2S6bO2S6c!#Ld+6aQ6cQ4WeS6dO3Q!#L_'!#7`-69Q!#9A'!#9014f!#90'S6eQ1cQ6B!#?3%!#>l,p!#K|-!#Kt>!#`<-!#Kt<6H!#KH,6fO!#K[26g!s95h!#Kn%6h!#7=$iQ5IQ!#Kd'!#Jy'4MO1S6jO1S6k!#J|+!sw$!s]$l!sT&!#KB-!tP$2O3Q6JO5S6mQ5SQ1P!vN'e!#<@+!#;Z-!#;'16M!#:y'!#Bj9!us%^O1S6n!uO+2S6o!w+5O7S6pQ3QQ!#Bb'6iO2S6q!#Bb&Q!#B]$5qO2Q6qO3dS6rQ!#BM&Q5zQ6i!#BH'6s!sp$!#B03!u^$!#B0$t!#B0&Q61!sa%6t!sa$uQ!#A~0p!{A&6?Q6_!#A~'6L!v/$4Q!#Ai,Q67Q!#A_'6l!#A_DbQ6A!#A_%`!#A_:!#7s%UO2S6v!#Aj,w!sF%p+01@O2S6x!{d1<Q5m!#Am%y!{o,5aQ4~!#@|%O4S6z!#ApB!#CN$S6{!#Ap&S6|!#As3c!ss%}!#AsD6!$:A$!#3D$lO4S6~!}P-n!#CZ&S70!ym&!#Ac-5qQ6CO3S71!#AX,q!#AX/Q6EQ6pO2S72f0Q6GQ72!#AN+g01VTQ4eQ6L!#iw+;f0!tm%g01X9S73!#[I&}O2S74!s4&6QO2S75O2O2S76!#6g-!uT+!s`,eO2!s]'L!ub%S77O2g01XVS78g01Y>S79!tX&3S7:g01Yj!th'O6S7!tj&Q7:Q77Q1;eO3S7<!#5?2!x,/!wD/!vs26R!#5E+7=!}`&!}9-q!#5?A!#50-3!sA7!s>16j!#4q,7>!#5+37?!s95@!#5?%7@O2O3S7Ag01[QS7BQ79!#4k&!#YZ,!si$2O3!sA7>!sA0!#5g'6kO2O3O4S7C!#5A/!vP&wQ!|O+!|>2!{$%76O2S7D!|I+Q1cQ7=O4S7E!#Q;9!#5G+S7FO2S7G!w75O7!#5G/7AO2S7H!#5G16oO2Q7HO3dS7I!#5G/7A!#5G'7J!#5G8!ud$O4O2S7K!#5G-!sa$7K!sa$Lg01\=S7M!{3$!#5'$E!v@3!s+6i!}e$UO4!z+$!#4l>!#FR%!}O$N!~[%!#4t$7O!#4t+!us$!w]2{Q5`!#4t$7Q!wh,5aQ50!#3}%!#OcC!#6`%S7R!#4q'7S!#4q26<!sp$!#4nC7N!#4n0!y@-nQ6^!#6X+7T!|v&!xe-r!#zs,2i2R1tpB012RQ78!{M$}Q6QO3S7UQ76f0O5!~M,!y{&!yY7!#@'<[!s8:3!~&:!s%14N!}X1V!s3/WO1!s$AS7X!~0'X!~0%Yg01]cS7Zg01^OS7[!}r7W!}r01I!sA-V!sA,12Q5MO1S7\Q!#{|53Q4OO1S7]!t^1^Q4TQ7\Q7^!t^%!yj$`!~i&!v~&3R!#8t$_AS7ag01__S7bQ1:Q76!xq'IO2S7cO3O1S7d!~T61!#6$-\!tI%e!tX1fO2S7g!#Aa6!sk+]O1S7hO1S7iO1S7!#6O'S7kO2S7ln010!s#$20000S7m!#3aDYO2S7n!#3a17GO2Q7n!~d$o!#3a0Y!#3a+p!#3a9`!#3a'q!#3a/YO1Q7q!sa$rg01`LS7sQ!#3^:7OQ!~S+!~B2!}2/!#<L'!#J4$J!}8$!#<S%]O2S7t!#<X&u!~w0!}>'f0!}=;S1y!}=$S!xm%Q7aQ!xc'g01b2S7vO3O1!#?j%7GQ56Q7\!s2$_O3O3!s?,6CO3!w`-101S7wQ7mg01bWS7xQ7dQ7FQ7fQ7kQ5S!zL$_!#{@%7fO2!s1'kO2O9S7yO4!#~q$fIQ1A!$15/!v_Xf0Q!vD%S7zO2S7{!vG8!u|4zQ!{V%Q7gQ!z85|!vu8!#Xr'!u5$<!u5iJf0!u4%}O2S7~!u4I}!u4?80!u4@!sl+!tQ+If<!z7$!~`&81Q3R!#g$$f0O2S82!|O&!s`5Jf=!s`-f0O3S83!sd$!sW:Lf?!sW44!vd<!s+56<Q5`!#=4$7P!#=4GsO2S85!#=4,!#=1+DO2S86!t:7UQ5W!#<N$87!x'$_!s^/CO2S88!x@<Mf@!x@$89O2S8:Q7R!#=hG5m!t@&;!#fM;!sQ+!#@/$S8!#=vI85!#=v1!uA+BO2S8=!s_'n!s_/f@O2S8>O2S8?Q6{O!#Ro-!zN$f!z=:@!z=+u!z=/i2T1CpB112Tf1!y7<Kf>!zJ0AQ3SO3S8B!#3M%1IO2S8CQ!#^?%I!#6+%7cO2S8DO3S8EdS8FQ8E!$3_%8D!#^n%!t=$g01dAS8G!#6u-Q73fNfAO2S8H!x#%I!}J$1S8J!tL$!|G%f1!$na$6S8K!u5,!sq+89O2!tl$O1S8L!u+&M!#f<%8I!tS/Q8G!$ev$!sR$N!t2-S8Of0Q8Hg01d^S8P!s1%fMfNfAg01h0S8QfNfJO2Q8QfA!}4$4O2S8RO6S8S!te08H!t1+T!t]&Ug01iSS8V!sO073fO!%4b$!vz$WO1S8X!sX$!sM&!sJ%PfC!sJ+YQ5xO!$Ax&!sK&W!s:$S8Z!t'-YO1S8[!uW&!$>y%inS8\Q8W!~]$4S8]Q8Z!#c\%!$C~%RQ8Gf1!#4&$^!s|$g01jOS8_!xe%f2f1O3S8`!%ZB'8aQ!sC+!#3\%bO1!ss,2f1O2S8c!tq&d!u0&8d!s],3f2O3S8e!sz'g01jh!tT%f1n20!{K'1!{L$!$zY&S!#TR$S8f!u9&8a!{I$S!s+$OS8gf0Q73fQfDO2S8h!$v3%S8i!tH+Q!s<$O3S8jO1S8k!#U+'kIS8l!}{,!#4~%x!$;E%S8mO2S8nQ3w!#UM5!$29%!sZ&yO2S8o!s]&pg01loS8qQ1FO1S8rO2S8sO2S8t!#o,'8u!#o,28mQ8q!{Q&3wO2S8vO1S8w!}c$8u!#V2/!sU&r!|[%x!$GD'!#eD'8nO2Q!sb&54!sS$wO2O6Q78g01mLS8yQ!uP%3S8zg01n8S8{!s9&2!#e=$1;Q8zQ8x!#VE$!#d[8!#6l>!#9<$S8|Q88!#9G$!#5k'GO2S8}!#9T@8o!#9I7JO2S8~!tA97P!tA%90!sV,FO2S91!#9V1IO2S9!$#n'!#9V3Sf!#7r%S93!t+,6:!t+&!#7N%S95!#9gA8=!sX&6!#9gC6x!sQ&7!t%%8!#9jA8pO2S99!#9e3HO2S9!#Pj,5>!wX-\!t2&;O4S9<!#9d,7g!#9H'{!#ZsJ3!#Kz0!#Md31!#PP4!%dc'S9=!s1,>O1S9!#Zz49@!s95A!#P'%9AO2O3S9BQ7BQ8y!#hu5!sd$!#[0,!sA/!#[K01EQ4JO1S9C!sI-=!#iy%9DO4S9E!#[@/!xe/!wn>8t!wc'9:Q!w40!}b&!#Q93!#OW$S9!$9/+2S9G!w`5!#Na19BO2S9!#[D27gO2Q9HO3dS9!#[D09B!#Na'9!#[D9!uh$O4O2S9!#[D/!sa$9K!sa$LQ!#[?R9;Q86!~h%9:!#E1GzO2S9M!~f8KO2S9N!t-16Q8}!~H%!#3$+!~;4TfG!~;'OQ!|}%!#DhC!#4o%S9P!~#;90!#DW950!#i#$9QQ!#3x+nQ4^Q!#3N&!y+&!xX-|!#Px-!#[2+8yQ99Q3wO3Q8tf0O5!#|Dy4v!#|-+!#|4+MO3g01o`S9R!s?$M!#dF$!#|FX4w!#<-%4w!$$|$8rO!#|G4~!#|GF!#=z&oQ8s!$'S'9MQ!#PJ=!s+59!yp-EO2S9S!zf&2!zf$S9T!ziC{O2S9U!yn%V!#c,&9W!s},LO2S9X!tD1P!{o$_O4S9YQ!{4,!zr4Uf!#G^$9ZO2S9[!z+&S9\O4S9]!z{C!}&%S9^!#cO'9_!z~46!sx%`!#4~;3oO2S9a!{4&b!|q-nQ4f!|X$S9c!{79}!#U:9;Q4DQ7v!$390!$2r&1!$2r$9dO2S9e!#Ba07c!#B$'9f!#B$21IQ9eO2O2Q9f!#Am%7c!#AZ-8D!sG'54!sT+!#AR$20CS9gQ7v!$#u+9dO3O3S9hg020oS9i!u$$K!s>%6S9j!#Ac%9hQ7c!#q&%9k!#Af2!wm/!w+89V!#8|$8~Q!ve%S9l!vh>!#=5<!s/'5KO1S9m!#<44n!#<4&n!w#%og022XS9pQ9g!#;[+9mO1S9q!#;[%9q!#e77!wi$Q9dO4S9r!#p-5!uf&!|L77cO2S9s!|9$S9tO4Q9XQ9\!#72$!uq+!#;r2[Q!#;e+S9uO2S9v!y}7!#;h0!zy$wO2S9x!#;k/9GO2Q9wO3dS9y!#;k0o!#;k+z!#;k9r!#;k'{!#;k/oO1Q9{!sa$|!#;kT7Q91!#4'$8~!#4'%}!v]050!vR&~!#;V-MO2S:!#~w09^Q92!#3e$:1Q!#4&+!#3e3VfI!#;Y%:2!~h&!#;YC!#5x%S:3!#3\':!#;\4PO!#Y5Fp,1Af|O2S:!#{p$:6!#Ao%!#5h'nQ4~!#5L%!#3f+!xg,~!#;w5!}E$f0O5g023DS:7Q9ug025!#X$&9uQ9u!$=r'9u!#kU0!#Bo$h!y}$:8!z0+:9O3!#Xv%9u!|L$::p+01Lp+01Kp+01Jp+01Ip+01HQ9ZQ4ep+01Ep+01Dp+01Cp+01Bp+01Ap+01@f~f}f|f{Q1Ffz!%'h|J!%$4BS:;Q1!%'3$J!%#n-S:<f0!t}$f~!%&~Z!u25!%H4$!$=:I!%,W$M!#?QA!%%Y&FO2f0!tvAfwOHOBi2U3sfE!s9$U!#?t%9M!#?t+!$:%+OB!sK%!s+$T!s:%!s2-T!s>1012T!#3N%8A!#X]$:=Q!#^o:8J!#[/%!#^?0:>!sF'L!si&?!#^#58N!sc-S:@f0Q8HQ8RO6S:!sJ+T!sg&BQ!#]+'8X!s:$!s4'Y!#\,,!s:'W!#]g$:C!s7'[!#]#,g025]S:D!#\R+:EQ:!uR$!#\R/^!#]z$8`!#\3%:FQ8b!sC'c!t0&G!tG&:GQ8e!t-+6?!#[`C2i2V1n!s1$VS:H!tL&:!#Dm$!&/8$VS:IQ8iQ8j!tj01AQ73!t-%Q1!%u:%!#^6%!#[o$:JQ3{!%0_&S:K!sG${Q3!#t^%!sf%2f1!sf&S:L!u;'L!sr,3!t&%:J!so'g026_!uMDPi2W1!%[K$WS:M!uM'K!uG$P!s+$WS:Nf0fSfFf1O3S:O!tC,S!tC%!s3%F!s3$O2S:P!sH,T!u%&Q!s6&G!s6&R!#GU5!#@CC!#7n0Q9!$6e1!#@[+!#Vg&l!#DB8!$|Y$1AfV!t\&S!|:&1!{U%i!yL$!$K=%p+01B!$|{2p+01@!$tj-!%,G/:J!t-$!$|~;!sy%!sd,1p+01C!%$X2!tq%N!tq&T!#J~M!#;}+!#=r$S:UQ9X!#^T1PO2S:V!#RwF!tl%2S:W!#Rz7SO2S:X!tO98~!tO&Y!sV,OO2S:Z!#^b1RO2S:[!s_'!#>r34fO!#>r&\!uU-!#^b%:]!#?'HN!sU&^!#^_C9!$_k%:_!#?9GQ:W!#qH:QO2S:!$Y%2!s_%!uJ%S:a!vN-}!tF&!$EG0!{/,p+01E!#LN01000i2X3ZZ!&<;$Xi2Y3RD!s3%Yi2Z2!s?&Zi2[2z!%Y7$[Q!%id+IO2S:cQ35O2S:d!{b3A!%,_3~!{_8!$OS&7cO1O2S:e!$Wp+I!{&&f!{}EA!{}3B!{}9M!sy&g!}pBF!}p7D!t3%!%9S1!}pKF!#k?$:h!%/v%p+01G!%3M>!zQ<!s+$:_Q:Z!}R%:X!}EK!tO$i!}E8VO2S:!$ia9:0!yu&kQ:[!}82UO2S:l!sR'!$-V4If3!}9'mQ:^!}$H!t'+NO2S:n!tK&o!}5E!#4[$S:p!}5Ji!}5;TO2S:q!s_'!}513O2S:rO2S:sQ:Y!}#>!%{_/i2\3ZZ!#>0$\i2]3RD!s3%]i2^2!s?&^i2_2z!#J;$_Q!|c5E!zU7C!zU7!|V$!|HG!%6[%:t!zU-F!%7P327ES:u!sB$p,1nQ:tfl!%Kp~!#JOH!%iM7!#HwAMQ3FQ3N!#Hw'aO7!%+^$!%LMXJ!#5g&FQ1Cf!#w:%:vO2Q1HQ:v!{c%!#Kr'!%LhBp+01J!zR&p,1n!s6$fm!yc$O!%mv$!#JO<4Q8CO1S:wf0!s0&xO7Q1z!w|,2sQ:t!t,%3!#O,Z!v{@HQ4uQ!%sB'!%S=EUQ1Af0Q2sQ3!%G4$!#e5&!#O6$KO1!ukA!sh%!uX$!uT$h!uT'!#8,$!{L+G!#8n+!uW$!v3$Ip,1nf0!#LG+!sP$f0O6!sG&H!wJ'G!sx'!s<$!sh$Bp!#SS'!si,g0293S:y!&GN$!sC$O!%d4$!&@d'!s;%3S:z!s>$!&:S'!s>+{Q!&&S&!s9$!~J$!&4s3!u5$O!&4v0:|!s`$!uQ,!t{$O3S:}Q1!&/P+!s<%2Q1H!uY+!#7E$~!tG1!&%@';0!&%@$!t]&!&%C';1O2S;2O2S;3O2S;4O2S;5O2S;6O2p+01@Q:yQ:zQ;6f{!s1${Q;5fw!s1$|Q;4fs!s1$}Q;3f0!s1$~Q;2!#3]~!#3]_J!{cD!%Y$/!#3]hIf!w#$7Q1Hf2!#3TUM!#3T1Mfp!zw$!#3TBQ:yQ;0Q;1fgff!#;&&!#=S&!t$$!$2v$S;8Q5!x\$H!%8Z$!{~$!#\N$Q;8!|F&;Q4DQ3wQ!%GC-!#<@$;O2S;9Q1o!s4%!$-7'73!#E:&O2S;:O4S;;!sL+Q7cQ7cO4S;<!#k$';=!#k$3!%FW';=Q3QQ;9Q;<!#k$/v!sG'54!sT+6Q78Q9gQ3wQ57O3S;>Q9i!u2$!%9[-!u%-Q;>Q!to%?Q;<Q;9!$,^M:kQ:!#Mw2WO2S;@!#CXJJO2S;AO2S;BO2S;C!#r3&;D!sx,ZO2S;E!#BI8:!$/#%;FQ:j!#e]$;G!sa,YO2S;H!sU'!#Cd&;:O!%-^,!#E]%S;I!y6%S;J!#CfA:[!sX&K!#em';L!#C\;:!%$/%;M!#C\H;!&-O%;NO2S;O!#Cb3XO2S;!#H,'nQ9sQ:oO4S;QO4S;R!#CS9L!#o:J!$+z-3!s%4[Q!%<@';S!#o\3;T!s95U!#oo%;UO2O3S;VQ!#oj-!$+?-!sd$!#og+!sA0S!sA'!vh$W!#ol5;DQ!y;+;GQ!xd/9sQ!xK,X!xK3!x%29sQ!wp%S;YQ5jQ!vp%S;Z!#p99!$To+O2S;[!w:8!#p91;VO2S;\!$+{2lO2Q;\O3dS;]!#p6/;V!#p6';^!#p68!v1$O4O2S;_!#p6-!sa$;_!sa$`Q7MQ;9Q;9!#p6J:oQ:q!~>%;P!~1KKO2S;aO2S;bO2S;c!~1+d!{&,[O2S;e!wM1KQ;@!}x&f!x9,!}k'g029NQ!#6c%O3O2!wl&O4S;g!}fC!#Mn%;h!}f,i!xc0!t1+k!t11F!t/%j!}lFa!#NJ1!z?,n!z?'S;kO!#N'+!yB1M!#pl5;?Q;<!$ac0!zE&!y~:!~:F!$8E3!%G:3;l!}{5m!}{'m!}{%n!}{0!$7_-!sd$2O3Q!%F5$4S;o!}c0!}6/!|o%!vv2;C!v^&PQ;Q!xP'p!$7::[Q7iO1S;q!tz,rO2S;s!}>HnO2S;t!}>2;[O2Q;t!|A$u!}>1n!}>,v!}>:o!}>+w!}>0nO1Q;w!sa$x!#zNA;dQ!|&+!{q2!#4K'O4S;y!#4x3i!#4x3!{#&z!w/,9QQ;HQ;kO4S;{!zK,s!zKC!#?=$;O!#?=%|Q;Bg02:HS;}!tJ$|!#:`0IO2S;~O2S<0Q;BQ!sK6NQ4aO2S<1O2S<2Q<0!sK6!$GO$;OO2!%`7$2Q<2Q9iQ;O!#@^&Q54!sq'O6g02:fS<3Q1!%4M&<1!t_'!#B/$!sk$S<4g02;CS<5Q1AQ<4Q<1Q4`!#<h$Q4aO3O4O6O6Q!sp/;~Q;AQ52Q;AO1O6O6!}M0p!vd6!}MC!#<U'!$C2@!#<y6!$iw+S<!&|Y,S<7!}p1!s$5S<8!~&&<8!~&$<9Q7ZQ!$ky'!#<d-!st$!$ky8!tD$!sA&!$kq2[Q!%h;&!t?%:Q!$kd$<:!t?%;O4S<<!~t&!vX&!$`i2c!$XI&<=!%A>+!#<e-!~P-<>O2S<?!$Yw1<@!~aG<9O2S<A!~a3sO2Q<AO3dS<B!~a0<9!~a+<C!~a9!uQ$!~a$<D!~a/!sa$<D!sa$EQ!$jT7!~1/!}j/!#5s+c!#9S'!#9B-!$iw+!}t9S!v~7!$ip-;s!$ip+<;O3O3S<F!sB,6CO3S<G!$iv0Q<@Q7xQ<=Q;rQ1`Q<>!$in%<;!$]<&`O2S<H!s4&!wm%IO9O4Q<5Q3RQ<=Q5x!#}L&!%B~$!$[h4!$\s$!#|r,g02;_!sJ/!#l<'<J!sO&S<!$]2&<!$]R$S<!#y3&<LQ<K!#y?&DQ!sY$3TO4Q8D!%:v,!t+/8DQ8D!tR+e!t#'=!s5%O4!y3'xQ<=!%=[%!s4$3R!#j,M;IQ:l!#BH%H!#BHJLO2S<MO2S<NO2S<O!#j33\O2S<!#9S1hQ;P!#iz$!#B_+a!#8z+O4S<Q!#B-B!#DB$S<!$|d+<S!#9q3K!ss%T!{,6<O!{,&!#:y'n!#:y&S<U!tU'V!~x,f0Q1aQ!~B3!{[/N!$@L3P!#SW%8lQ;b!$?C%!$[f5<MQ8qQ1IO1O2S<WO2S<X!#TD'<Y!#TD2;aQ8qQ8DO1S<!'6D$<Y!$[=2!sJ%!sy%O2S<[O!$[B3;bO2Q!sg&54Q;a!s3%6!$Ja%!u#%3S<\Q8{!u5'!$[8'<\Q<[!$[82!vM&<?!v48Q!$V#Y[Q9>O1S<]!#9>4^!s95_!#9Q&_!#88$`!$UQ;!sd$!#OR,q!sA-]!sA&9DO4S<a!#Dm/!zZ/!yq8!|8%<X!#HU'EQ!yh'!#Dr9!$90+O2S<b!yk:!#9+0`O2S<c!#9+1<?O2Q<cO3d!#9%0`!#9%&!#8~9a!#8~'d!#8~/`O1Q<dO3d!$@-S;MQ:j!#3T%E!#3TJMO2S<!$H@%!#3N1]O2S<!%bE0<RQ;H!#3N$!#3h+a!~W,O4S<!#NVC!#5H$S<!#NV+<!#FA4hO!#Y,/9Q!#4g,n!#4g&S<j!xS-!x41O!#FL88yQ<N!|u$Q<X!$TX~!$TX,4vQ!$TH%EO!$THc4w!#3m,!$TE1p+01Q!$THM<MQ<W!$TH'<e!t=$!#:\LFQ;@!z-&e!$G6$<k!z1F!''A%S<l!z14^O2S<!%g>0<h!{4$!z1$f!z11!y:$S<nO4S<o!z4C!|$%S<p!#}#79sQ<!#[9$<q!z4-b!{M-n!{M'S<r!z4<P!#:/3NQ9jQ!$Q'4!u#/!tA/!s+&kQ<l!#4y$<PQ!t>%S<s!tAAQ9oQ!$OQ=!wb%9tO4Q<mQ<n!$$_$!s{+!wl%:9O2S<t!uI:Q!$Nc1<b!$Nc&Q9zQ!$MiU;KQ;!$m0$!w/$!#4a%!$MU0_O2S<u!uA1p!z0$!y&$!yD+a!x3,!$'2C!zv&S<v!x|<!#4/1!s+&k!{::O!#[K-!zf,n!zf,!yG,!v|0Q!#4U5!$M6'Q:7Q:9g02<:!}h&:9!$M1-:9Q!$Le,:9!~p$+01^p+01]p+01\p+01[p+01Z!#Mu$p+01Wp+01Vp+01Up+01Tp+01Sp+01R!t`$!xc$!uK$p!#;T$If!#5|<:;Q!$KN&!si$Q!$KQ~!$KQCE!#6ZAQ:c!$KIBp+01JOH!$Jx&Q1CQ<e!#6q+!$KB4Q<=!s;/OB!s?'i2`4INV'!s4$`i2a3ZS!s3%a!sS%!s2'012\!s+$]!s+$^fNf0fJfFfEO9!s8$!$L&$X!s+$Y!s+$ZfWf0fSfOfN!sJ'!$F=$!$F;'!%i'%!$F;$!$M47!$M@An0112P01!#O^$f0!$$d%!sJ%PQ75g02<TS<wf<!$R|q!#ziZg02><S<xg02>c!s9$DQ1AQ2uO2Q1:O3S<y!#{-'S<z!#|&'<z!$T2C<{Q!$;y%y!#zb-S<|f0!%,b$!sU$!%gJ<2O6Q74Q<wfI!vL<<{Q!sv$NfJ!svG!z$,!s-3!yi/!y,'11!y,5!yq+^!yS+!sL?_!sL7!%p2$i2b1e!tK$b!zj/!tKHZ!tKH[!tK=!tF%i2c3SPR!s3$ci2d2ST!s_$di2e2FR!s2$e!t_+0!t99i2f1K!s1$f!tdCi2g2Z!%/&$g!sREh3BL!t#%h!sSEi2WM!s2$i!sREj2M!x^%j!sREk2MI!s2$k!sR?2!sR$l3HKN!sS$li2m2H!s_%mi2n2Ho!s2$ni2o3INV!s3$!s9%!t8%!$G\$!#:l$!#A;$4!s+$5!s+$6!s+$7!s+$8!s+$!#4o$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@Q10Q1eQ1;!s%L!']qAQ1|fBO1O!'gz3Q!'gf3Q1|fD!sQ3!'^3>!sa1F!t49hQ1j!s+$r!s+$t!s+$y!$5'$!'\3/!st1G!st5S<}!'>r1<}!$=%$<}!':d'!'ZAa26!tW3H!tW3S<~!t8%!'ZL&<~O2!'ZI~!'ZI-!'Z?$!'Z0$!'Yy$!'YK7!u91J!vj6=0!vj2=0!vj%=0!vj,!'YB1!'Y3$!'X|$!'XN7!tE1K!tE71!tE31!tE&1!tE,!'XE^2D!tU3L!x/4=!t'%2E!s]&=2O2!'XX~!'XX-!'XI$!'X:$!'Wd7!u31N!vb73!vb33!vb&3!vb,!'W[/!'WL$!'Vv7!t=1O!t=74!t=34!t=&4!t=,!'Vm\2O!tS3P!ww5!%Nb$2P!ww'5O2!'W$~!'W$-!'Vq$!'VC7!u,1R!vZ76!vZ36!vZ&6!vZ,!'V:,!'Ud7!t51S!t577!t537!t5&7!t5,!'U[Z2X!tQ3T!wg58!t2%Y!wg'8O2!'Un~!'Un-!'U@7!u#1V!vR79!vR39!vR&9!vR,!'U7:!t,1W!t,7:!t,3:!t,&:!t,,!'U-X2_!tO3X!wW5;!t0%!'4>&=;O2!'UA~!'UA=!ty1Y!#>d;!'Q[,!#?}3Z!w$7<!vo&<!vo,!'UV8!sr1[!sr7!'n-%=!'n-+!'UMW2e!t<3\!wa5!%Wk$2f!wa'>O2!'U`~!'U`=!ty1]!v77?!v7&?!v7,!v~$2iQ!'U5W2k!tE3`!v@5@!t7%!%R?&=@O2!'UH~!'UH-2mQ2nQ2oQ2q!tw3d!tw3Q1A!#~R&!sP1e!uI5!$&k%1Af0Q=AO3S=BeQ=Bg02?F!#^+%!sk2!'{>$=C!sn,S=DO2S=E!sJ$!sS,f!+$F/S=!$Xb&S=G!$k=+!sU'=F!sQ/HO2S=IQ=GO3g02@1S=JQ!#kY,O1!u#$pB012O!s9-Q1Ag02@VQ8bO!#L{$!%X:&=KQ=EQ=Ig02A4S=!#lO&!s%0D!s{/!s1:D!tU'Q!t:%AZS=M!tH+B=S=NQ1D!#OL$!&/5'!s+%VS=O!uc$F!wc'!v&$PQ=DQ=HQ!tb9C!tbFC!tb/Q!t]'Q=NQ1C!tX;QQ=CQ=Fg02BaS=RQ10!tC-G!s%$!t;90!u3'Gf0O1!s}&OS=S!y1&Q=FQ!sv&!sy+|!sy+!#Om%!xW,T!sf'Ug02CFS=Vff!yQ'!t7+!&:~$<S=WO<!sc'!s-+!sL&!sy,XOBOBQ=GQ=G!v1'GO2O<g02CjS=Y!{U&1Q=EO3S=Z!s6,IO3S=[Q!z&G=Kf1f!tK&f1O2Q=!#<l-!sV,=U!u7'1S=\O1S=]!tz/^O2Q!zK_!yh+!y]&^!y]`!y+&]Q!y#N!xg-\Q!wg8!wW%O<f0O4Q=[g02DQS=_fgO1!#8C&GfgO1O2!$gLug02E6S=`Q1!$kT$!%N@,!'\?+!wV,aO3S=bQ=aO3O3S=c!#yB+!si+=bO3S=d!&sh$=e!$hLP!#5F,T!#7-0f!#6;+=T!#6#%!$hm+Q1GfmO1!$hoBi2p4cstr!s4$pi2q6heq_i!#\J$qO4i2r5!s8$!s7$r!#8G'!#7^1e!#9E2!tZ$S=geQ=gQ2rfVp!'AF&U!$|]%T!%1p$FO2f@!}+'EO2Q=ZeS=hQ=ZQ!}/+2!#9G2g!|+%i!wO/jO2S=k!%1,'!sZ/C!yF&!sU,!t{/O3S=l!}yK2f!%~$%f2O2Q=k!}y>!ts&mO1S=n!tx/o!}yojQ=o!}ydiQ=n!}yUgO1Q=m!#7b;=UQ=Vfg!wB'!#7B'!&K`$<!~VBS=pQ=lQ=_fh!~T/h!va%q!$+:BAQ1lQ39g02EYS=rg02FES=s!~>%FnS=t!s1%GW!sR$FO2S=ug02H@S=v!s9$~O2S=wO3Q!s\'HiS=x!s1%IR!sI$U!xA+yQ!s\&}O2S=zO3S={!s_%!s?'!+=U%2S=|!s9'fO2S=}O3S=~O3S>0O3g02J3S>!z_$!#4l$O3S>2!#4q+!'db$[f!s1+!#vx$f3!'dw%3O2S>3O4O4S>4!#qtC!#wMEGQ1AQ4MO2S>5!#4g%S>6!$nlC!t$@`Q4uQ!#6_7>5Q=aO3S>7!#6O&>8!tD+9!$p2N!'L|J!%_;%S>!'L|&S>;O8!$p%Ji2s4__x!#jX$!x\$!s%%;7!#446f3!~d-><!#421>=Q;7!{O&!#5x$3f4O2S>!'Er&!$pf1!#u0'!$pl,s!#8F$nO1f9f\f5f6fZ!#{6%!#|4<B212!'n?$q!#83%!#6}%!}7/!}$=!$uN,!#<b5!zo,>3O4S>?!#yIZ!'l585!'l5B4v!'l5,[!wC+@!x\+AO7S>B!'PNN>!'PN+!sn+!$vHMs!s+$M!vU1hf3Q1HQ4wf!#Qc$>C!xx$C!xx&1f!s;$D!#4W$>EQ3cO2f3O!'P|:s!$vj3f\f9O2S>F!'Q%%9f\f@!$vcB!y15!'Q=CW!%;]3Uf!#>O'!'ObQVf3!#Of&>GO1fWO!'Q;[!'g;->G!tWSWf4!u9'!'g/8!tT%!#VB2f!#VB0efdfcQ1Xfb!#VB+!%Ym%VO2S>H!$|,$!sC&>HO2Q:r!'^S$f^f]!#V'W\f[fZfY!#V'4X!#YE2!vW:Z!x>4Xf5!x>ZY!+SN$!x>$IO1fZO!'Q>J[!x,/IO!'Q>QZf7!x,,[O!'Q=Bj!w}1ifhfgQ1Xff!w}4ZO2S>Jf7!w}/JO2Q46!x[%fbfa!w}X!xa&!w}5\!w}2!'Q<4^!ww1>F!wq2!'Q5H]!+OL$!wq$KO1f^O!'Q4B!'e`->KO!'Q4Q^f;!wi,_O!'Q3@n!wg1mflfkQ1Xfj!wg4^O2S>Lf;!wg/LO2Q6L!xE%fffe!wgX!xK&!wg5`!wg3!vA-a!|Z4_f<!|Z4!'Q1Haf>O2S>!%/e%!'`/4Q2rfc!#N2'b!xy$M!#9,$M!#`x8s!#`x3>N!#`x'>Q>NO3S>OeS>PQ>O!#NZ+?!sn3tO1O1S>Q!#@z-RO2S>S!#NZ'?!#NZ2t!#NZ=>T!#NZJ?f?!#NZ%?O2Q>S!#NZ=!ts&UO1S>V!tx/W!#NZm>RQ>W!#NZb>QQ>V!#NZTtO1Q>U!#NZAt!wB'!#NZ't!#NZH>XQ>TQ=_fu!#NZ-u!va%Y!#NZD!#LA,!#KmD!#K5D!#J9|dO3S>Z!#Ck'!%;9O!#J-0!#IU1>>!%L?%!#ILL{O1fFfif5f6fg!#ILU!}o%!x%0!wr=!#IL?!#I<D!#GxQZ!#Gxs!#Gg->D!'20$>[!#G^UifFO2S>\!#G^%FfifM!#G^ud!#8j3bf?O!'qtXcf@!s`&S>]O1fd!#G^\!'n@->]!tWSdfA!u9'!'n48!tT%!#=v2s!#=v0rfqfpQ1X!'^%,!#=v&!uY$^!&VG$!#=v&^O2Q8>!'gB$fkfj!#=vW!#>\%!#=v4e!#G^Ig!x>4efB!x>ZffC!x>+_O1fg!#G^Kh!x,/_!#G^RgfD!x,,h!#G^Cw!w}1vfuftQ1Xfs!w}4gO2S>`fD!w}/`!s1'fDO2!xb%fofn!x+X!xh&!x+5i!#GeCk!#Ge1\!wx2!#GeHjfG!wx+aO1fk!#GeC!'nV->a!#GeRkfH!wp,l!#GeA{!wn1zfyfxQ1Xfw!wn4kO2S>b!&:U$!wn'bO2Q4e!xL%fsfr!wgX!xK&!wg5m!#Ge=n!|a4lfIO!'qpXnfKO2S>c!vR'o!vR3!%O<'!v2+4j!sZ%dO2S>e!%OQ-!'DO5!'F_B4!'<^'S>!&;A3>d!%Nv&>f!'DXA>!'bs$O2S>!|c$h!~>&!'DQ?Q6UfLO2S>i!%63&21O4S>j!tb&!'DP5>hO!'DP2!tw&aO2S>!y?$l!'D[4!'DQ$>hQ>lQ!'DF4>gQ>kQ4s!#KV7p+01A!#KY4m!#KY'KQ>mO3S>neQ>n!#KV+L!sn6B!#Id$o!#I_-pO2S>qO3S>r!s`6CQ1G!s`&!#K_<s!#K_JLfL!#K_%LO2Q>q!#K_<!t|-tO1S>u!u%/v!#KbnpQ>v!#KbcoQ>u!#KbS!vv'>t!#Ke@!sN$!wN-!#Kk&!vB'!#KnDQ>sQ=_p+01C!#Kn,!s6&!#~{A!s%%!#Fw=!#FUD!'s&4>@O3S>w!'s&%!&N_5!sG%x!$#M%!|k%y!$y>O!s+$!#KA,!zE$Q1Cf0Q>EO2!{D&!#h7$S>z!'z~%!#K:6fSfvp,1AO3!#FlT!'LU35=!{&%{f>!'LR'>{!#3f+lQ2!'LR-4z!#4r%!'LB$!'{Q'!#7?']Q!'L,-!sF+!'r_'^!'r_5y!'L,&4]O1O6Q>j!'Kp<>e!'q{'Q54!#79'!'Kp&>e!%Fe$>|Q59Q>e!'qY2!'Kb%pQ>|Q!'Kb&>}Q!'q3->}Q5?!%1W-!$qE$@!#=40~f}f|Q1Xf{!#<o&iO2S>~Q6v!#Ae%LO2S?0!#=]$fwfv!#=#W!#=c%!#=#4!'31+5H!'b1$!$x92!';D=4^!';9/!s\0|!%Sf4Q?0O2!&}p%!$w5;>~!$vz&5\Q!'Cp&!u+$!'N<,!'//,S?1Q5wQ5{Q62!'Hj1q!x;'~!'cj3!'Hj>!'cK3!'$T=5m!'9`;!'9>1!$yc,f!&^k$!'9M$S?2!%V[D7NfMO2S?3O2S?4!v?&S?5!'9X/5W!'9X+?6!'GE'!'ai/r!'G73?1O2S?7!'G7$?7!'a_0>~Q!'`w?r!#A>B!'`b,?8!#A>3i!'V&&?8!#A>/q!#A>31CfofL!#D;'S?9O2S?:!#AD9r!t2,?!'a7%!#A:%?;!#A::qQ?:!#A:'q!ts1OO2S?<O2S?=!'^o:qO2S?>Q?>Q?:Q?=Q!'^o$?>!+-Y-!#AL$?9Q?<!#AL+>qO2Q>reQ>r!#@s+M!#@s5CO1O1S??!#>p,?@O2S?A!#eN'M!#@p5C!#@p=?B!#@pJM!#g|&fMO2Q?A!#@p@!ty&CO1S?D!t~/E!#@pm?@Q?E!#@pb??Q?D!#@pWCO1Q?C!#@pD!wN/!#@p-C!#@pH?B!#@p%D!#@p1D!#@p~!#@p3>w!'eK3!#@T'!'k#$!#@Qi[!#@Q$>z!s}&!#@G7Tfw!#@Gk6b!zY%Ff2!#@G'?F!~s,=!#@G06[!#@G/!'la'!'eN'LQ!'eN/R!#@G16M!'eN5Z!'eN'LO1O6Q?;!#@G=~!'e9/!#6B&!#@G'~Q6_O3S?GQ59Q>~!'e'9qQ?G!#@G'?HQ!'dn-?HQ!'dg<!#;R=4f!#;R'S?IQ1cQ?6!#=Q4!'<:'Q6iQ!'b81!s\%!s2&!#;],!#;/16M!#;/'!t-&!'WV,!'=B,S?JQ6rQ6sQ!'`E3r!vM&?4!'`Es]!';;&!u&$!&v>EqO2S?!x?&!%p8$?LQ!'9D+!w1%RQ5\!%p'$?M!wH,!'`@$!#?/$O4S?N!%;388!'zy8!#?y-!'T#$!':>$S?O!#?yD?Kf!$op&!#?s$P!x{-n!#AO-!#?p'!'`%/s!#?p4JO2S?Q!#?p%QO1O;Q7;Q!']p4!u]/!ty/!tQ26R!zN-R!y@5s!zH+7!'XY%!#Fy2!wN/!w=27D!w=+!{P$RO4S?S!u]%G!t15O7Q7IQ7JQ7!&}$T5c!'@c&!uU$!yhFrO2S?T!yh0!&{e$!s|-8<!z^$!yh$V!z,-aQ50!'@6'!ye:7!ye8:a!'C&%!ySFTf!%A]/!vx,nQ6^!{7-W!&$Z&!vr,t!#ay,!%O4'!'Xd4!wS>Q7YQ!'U4'!sN'm!w{9oQ7pQ7rQ!'Q[=!vz/!vi27u!vi0!uE'!'P~,!uD5SQ7wQ7mQ!'OIJ!tM?{!tM8Q!'NW,!tN/!%Kl&!tC%<!tC[~!tC980!tC@!'ME$82Q!'Lh$!'L=O7R!'7^&!td$!|0FuO2S?X!|0-Q91!sy08|!uK$_O4Q9S!uS,8:Q8!',d?9;!#6iCR!tE$8;!|9JX!sW%!|9'!'N$+nQ8?Q!'L&$O!#;O&!'JT,w!w'1!'JO%8B!%k6%8KQ8MQ8SQ8UQ!'Dk$8fQ8gQ8iQ!'As&Q!'An-9MfWO2S?YO2S?!$oL%!s8%[O!'Ao;9UfXO2S?\!'A++!s_%!s<$]O2S?!%a>$2S?_!#P8+`!#P82?Y!sg,?[O2O1S?!%wp$?bQ?`Q3QQ1;Q?bO!%e>3?ZO2Q!sR%Q54Q?Y!s3%!%e>&?ZQ?[O3S?cQ8{!s4&!%e>+?cQ?b!'AP>9W!&wX+!'+K193!&ua'S?d!yC3!''b1!#Xm%]O!&x$&S?e!y1B?\O2S?f!y,+!''o,5>!''o$?g!y0-!'><,!'$,+9BQ!';>1!ty/!tR>?_!tG-!t60!',#8Q9IQ9JQ!'9FI!&|:1:6!}['!&|&'!&{q19O!&{X'S?h!w33:!}B=Y!y/$!&{H$S?i!%bD/!&zw/^!x<$S?j!ua9!&zz6!yx&fQ?]O3Q?_f0O5!#6Z%X!#6Z8!u1/!t[/!wC2!|p/:5f!}H$kQ8q!$pM$!#31+9NQ!t~G!#7$&!#q\:N!#q\3?l!#q\'XQ?lO3S?meS?nQ?m!#Wj+Y!sq6O!#Uo$!#q_-?pO2S?q!#Wj'Y!#Wj5O!#Wj>r!#WjJYf!%q_$AfYO2Q?!#q\A!ty&sO1S?t!t~/u!#WjnpQ?u!#WjcoQ?t!#WjWOO1Q?s!#WjDO!wN-!#Wj-O!#WjGS?vQ?r!#Wm%P!#Wm1P!vs%w!#Wp|!%kE->x!%kE%>@!#WZg!%kN$>zQ8qf2!v'$!#WW8`p+01D!#WZX!t9&9UQ1CQ?\Q8qfX!t9%!%ks%:5!tb$!#AdK90!&p>&Q9N!%ks$?x!#AgB}O2S?y!~\%z!#75'n!#6f03Q8~!#Aj$!'4S+aQ9[!#6_'{O4S?|!#Ap8:U!#ApC!%{u$9^!ss%}!%kd/!#8]+!'@8$6O4S?~!#5T7p!#q=$!#5W3!%kd7!t}/?!+436?z!#6l%XQ!t>%S@0!tAA!%kdA!wS%9t!w#%?{!#EA$!s{,v!u>:Q9y!%kBY96!&xb&!ve$!%kB-:Z!sP0:!&x]$_!xk0aQ:!w\'!#G=::b!xKD[!xK$:3O!%k3Jf~!#;3-!z0,!'9=$!z0$!xk,!vS0A!#=D5!%k0/9uQ!'8A$Np+01Mp!'8K0!'8A+Gp+01Fp!'8KDZf|!#<N;!%I;4@1!#<N'ZQ@1O3S@2eS@3Q@2!#<N+[!sq6QO1O1S@4!#:N,@5O2S@6!#<N'[!#<N5Q!#<N=@7!#<NJ[f[!#<N%[O2Q@6!#<N@!ty&8O1S@9!t~/:!#<Nm@5Q@:!#<Nb@4Q@9!#<NWQO1Q@8!#<NDQ!wN-!#<N-Q!#<NH@;Q@7!#<N%R!#<N1R!vs%<!%qlF!{/$DO2!#:@S!zX%!tU3@<!#=kB!$|p%J_S@=!${T&x!s+$yQ=|O3Q=}O3S@>Q=r!sE'}Q=wO3Q>!z]$!${K+!$sW2!${=%!s632Q3!#^N$@?!$VTd!&riE!$z<+@@!'C-/!$QtH!vF'!'&<$Af1!}r/f!}`-S@A!#3G0BO3S@CQ;7!$V7:f0!y7&XO1fbf5f6!,DPB!xf5fy!%us0!#KK$YO!%ur/Q?^Q<wfXQ!#J=$!#D:2!#D$DlQ39Q!y6,{!y'$!y$1vQ1AQ20O2S@D!y3&S@E!y68!xgg!x:/!y1Y3F!%87&KO2S@F!#E_&!%t5-!y;U@CQ1Hf!%hV$S@GQ3~!$\'@!xr+VO1f`f5f6p+01A!$WdU2O6!'GfU!'GX':>Q:?Q:AQ:BQ!'E;$:HQ!'C[':MQ:NQ:OQ!'@o$:QQ!'@U7!#C/C!#_?2y!#D~$!#S4'!#CF&!#Y#&l!#D^;f0Q!'@JCD!'-%6Bf^O!$ur3!'5WJDf`!sc'1p+01E!$KZ2!'@;O:]Q!'2x%Q:[!&=yJEO2S@!$OU$!#Iy&l!s|1pQ:!+Gz$Q!'2]+aQ:\!'2H'!#DN9k!#DNC!#`R$!'5X$!xLE@H!sW%!#DM'!#J=,:aQ!'?G$!xZ:G!#dh1!|E'X!s+$Y!s+$Z!{&$[!'3j5C!xg7Af]!xg4!'3iKCf_!xg0D!xg4!'<}BH!tb7FfbO!'<|[HfdO2S@I!$S#%p+01I!$VV>!zKB^!&w/&!yg$!zKIHO2S@J!zK/;!t61;I!zC$_O4Q;@!zK-mQ:k!zK?;M!zKDd!zK%o!zKJJ!sW%!zK+j!zK-sQ:p!zK>J!#l53\!s+$]!s+$^!zE$!';16G!xa7EfaO!';0[GfcO2S@K!xa-H!zH4up!'/{&Q@Kfn!#Lc;!%cc3S@L!#Lc'cQ@LO3S@MeQ@M!#L`+d!sn6Z!#Je$N!#AB-OO2S@PO3S@Q!s`6!#Lc&Z!tN/S@R!#Lf2S!#LfJdfd!#Lf%dO2Q@P!#Lf@!u#&TO1S@U!tO/V!#LfnOQ@V!#LfcNQ@U!#LfWZO1Q@T!#LfDZ!wQ-!#Lf-Z!#LfGQ@S!#Dw%[!#Lc1[O!$:z=!$th0!#E7&!#D~+t!s+$uQ@D!%Hj&!#K[,wO3S@WQ=~!{_$!%Go1@X!%GoL4O2S@YO4O4S@Z!${$~!${$'!%A-O6O6Q>AO7S@[!$|%N!'E#[!,K~+>A!$|7&!$x0Ni2t4__x!&2{$!+^8$!%A81AQ3}!~l&!%G[0!#X{/\!~d3]Q1hf6!$xz$!'97$S@^f!,xj$@_Q3!'>Y$!'F>&4f5O2S@`O2Q1HQ@`f6O!$}Y:!$yU<t!s+$!':#2OfkO2O2!{H&aO1p,1nfk!sA%5f6frp+01MO9!vA$!#TlN:wQ!'Fh,!#7b$2sQ@K!#?Y$!&J2&@PO2Q@QeQ@Q!#79+e!#795[!#58$a!vv/bO2S@cO3S@d!s`6C!}n,!s[/e!wS3f!#79Jefe!#79%eO2Q@c!#79@!u#&gO1S@h!tO/i!#79nbQ@i!#79caQ@h!#79W[O1Q@g!#79D[!wQ-!#79-[!#79If!#79%\!#791\O!$K5H!#73&@>!#6\3j!%,6M!%Uw[@!%Uw$@k!%Uw&@l!#TK2!tA]!%f61@kO3S@m!%Uw$@n!t64!sw?>:!$gD,HQ@m!#t|'!%3JZ@C!#5u+!%eS&><O2S@!+Ky%@!-:5'!~}$^!s<$!#\w%!sT$@\O2S@q!#u\%!%3vBp+01bO1flp+01Pf6fk!#VwT!t]-I!t]'p!'H&$!t`%R!#7O$r!#v''!#FL'I!~y$!uO%!u|%Bp!#lU'!'QH+Q!'QC-KO!'QC5KO3S@!&BJ$!'QC/!s>$u!s>$!'Oz&Kp,1!'QC9JO!'QC0@v!s`$zp!'Qz%nQ@sO3S@wQ!&';-@s!#9`%s!&#Z&S@x!tA1!'Q='@y!'Q=+!-Ym,S@zO2S@{O2S@|O2S@}O2S@~O2SA0!'Q=$AQ:yQ@tQA0f|!s1$uQ@~fx!s1$vQ@}ft!s1$wQ@|f1!s1$xQ@{!#9+&cO2Q@deQ@d!#9++f!#9+5!+o5$A!#8O-A2O2SA3O3SA4!s`6C!#3a+!s[/5!#9+1A6!#9+Jff!+8X$AffO2QA3!#9+@!u#&7O1SA8!tO/9!#9+mA2QA9!#9+bA1QA8!#9+W\O1QA7!#9+D\!wQ-!#9+-\!#9+HA6!#9+%]!#9+1]!#I?N!#HM,!#Gy~!#Gy+!#GBf>;!#86C!%@D/!#GBU!s+$!#G:<@]Q!#FG/IQ2sQ@!-1S$SA!&<9%A:!#FImQfm!#FI,c!#FI%m!sA%5f6ftp+01O!#FIVyQ@yQ@zfhf!$?:%!s$'!#8D&!#8g&eO2!,Dw0!'Yn-!#8~$!%1X/feO2SA;!%1M-;9Q!'YJ-!#[4&ff!$}-$A<O2SA=!'Y_$A>!$Et'A?!$Et1fe!$y?&A?Q!'Y^$!s{5e!%0Y&!su%@O!$F$3A;!$z0-!s{'!'Z,&A;!$z/$AAQ9iQA;!'Z,<AAQ;:O4QA@!'Z&8!'WD4!'Qw1!#^f-fO2SAB!'MC'!#^iD;A!sZ%CO2SAD!#^o&!'HZ%SAE!#^d9!'@y+;VQ!'TM1!'SxC!tQ%A=!tu+SAFQ5jQ!t<%SAG!t?$!'Sa<;]Q;^Q!'R==!'P/-!'O2HfgO2SA!#k0%l!'<_4!'N{E!'`{+!xo%B!$zc$!xJ%>!$X;0!uYAQ;nQ!'M\=!vK%!uHAAC!'Fy&AI!xC2!w&%J!tO%!'MM;;uQ;vQ!'L%=!'KTC!t`1fg!}\&!$dg$!'Kn%ALQ5jQ!'K]UAD!|m&MQAI!'Jf%AM!}Y4D!'Jf+AI!}?$D!'Jf-!vD'!'IQ/!v9AQ<9Q!'FJ'!sQ&!'BJ1!#42$3O1SAN!':d6SAO!w<;<BQ<CQ!'D\F!vX%!xsBH!w:&P!{><!'DwSA=!'Dw&<FQ!'DP3AOQ7xQAN!'DP5<HQ!'D:%!#@?$A3O2QA4eQA4!#F#+g!#F#5!/Iz$A!%b^-ARO2SASO3SAT!s`6C!#@\+!s[/U!#F#2V!#F#Jgfg!#F#%gO2QAS!#F#@!u#&WO1SAX!tO/Y!#F#nRQAY!#F#cQQAX!#F#W]O1QAW!#F#D]!wQ-!#F#-]!#F#IV!#F#%^!#F#1^!#X,E!#Wg,!'vpE!#WgEc!#W@l!&>4+!#V|G=d!#V|,`Q!%?%,!$-4Q!|;%1Q=fO3SAZ!#W$4!-sB$!|6,SA!-]e$O3SA\!#UU%!#CY%AO2SA]Q1Cf3!%?\+!$-w9fn!x#&dO1f6fm!$4kT!tJ0A5O2QA<!#Vd'!s<&UO2SA^!s7$!#{Q3!'LS4!'L12a!'@X%!$ZfG<Mfh!#9S%SA_!#6^,!'EU1!#6=13o!#8j%!'LMT!$[7&ASO2QATeQAT!#67+h!#675^!#46$`!#41-!t}$b!$E3'h!#645^!#640c!#642d!#64Jhfh!#64%hO2QAb!#64@!t|&eO1SAf!tO/g!#64naQAg!#64c`QAf!#64W^O1QAe!#64D^!wQ-!#64-^!#64Id!#64%_!#641_O!#g;H!#6:0!#vN$!s+$@Yf2!#vY&O4!&7k%!#6Y`!&70$5O2SAhQ4uQ!#f~h!sr&!#fbP!%Nt'@m!%O37AhO3!#6zV!s+$!#Um%!w+0!};%3Q@B!}H+4Q!#fu,1CQ@^Q@qO!%OM&@^f5!#FQ&3!#UfFf0fo!xk&e!#d#$Sp,1Af6fn!%sxU!td+;aQA^O2QAP!#7%+CQ<!%?v&AcO2SAiO!+9r$!#714!'P63<!#JY=!#5-+!{9+!#4?,2SAjO2!'PC4bQ;eQ!'P2/!#FG2j!#Ht'k!#73BO!#735!,Bb1!ud$!#8%%!${^$3UQ3RQAkf0O!,IR<!uT2a!uT3Q!,Ih+!$7EM;hQ;H!'H&%f!$7EJPO2SAlO!$7E,!sN$p+01`O2!wu1vQ<!'b2%!'Hm+a!'Gb+!'HSD!,7z%Am!$7`B!v@3b!v@1SAnO2SAoO2Q<!+LsIAlQAnO!$8+,!'Jf+n!'Jf-!yM/f!#=FCR!$8E3!,H};!uH2`!xb:SAp!+f$%!,He;Q!,H`1!t$2c!vJ3q!s,%rf!,Hv$As!,Hv6!t+6!v~$!,G<%At!td%!~T%ArQ8Of0QAqQ8P!s+$QQAq!#9u%c!#9u1c!#9uF!#z/&>0!#z/%!$P^'}Q!$P20!$P4O!#g@-!#9FU>5!#I+9!srY3FQ!$PS'SAu!$1G`EQ3FQ=d!ti'!#JgB<xQ!'G3,!$QnS3WQA\Q1Hf3Q!#wF'!#ur$oO2Q2pQ@o!/&j%!#i+@f0fs!y-&iO1f5!$/v$T!#z2H!{-%v!zk2Aq!zc+w!|I&!,Nq0!|-2d!|-1!'sZ$AxO1SAy!,O/1!s`2e!s`8z!+qD,!#8M&x!'tN$A{!tW,AzO1SA|!+r>-8\QAx!+ql$QA{!%1P$f0!tD3!/w'2A}!,M-&A~!,M-+!s<$O3SB0!#>/$f!u#$!uf$!};$p+01bp+01a!'Um+!'V47p+01Yp+01Xp!'V80f<!$DU;g!$DU3B!$j:+qQB1O3SB2eSB3QB!$j:,r!sq6!+}}$B!$8=-B5O2SB!$j:+r!#L,5h!tN/!#L&1B!$j:Krf!-IH$AfrO2QB!$j:A!ty&8O1SB!$j:-B!$j:nB5QB!$j:cB4QB!$j:XhO1QB!$j:Eh!wN-!#L&-h!#L&GSB;QB!$hc&i!#961i!vs%!$j:G!{3$[!$j:U!zX%!tU3B<!$c}K}!$Er5!$d1$!s:$@WQ=z!$Ed'O!$czX!#:JF!#]DJ!#9u-!#91A!#:U-!#9,QAZQ@GQ1HQA]Q1KO2!#8e=y!x]&oO1!$ch$Z!#[tTp+01QO!,+v$!,+KNAp!,&c$!#BR:As!+,o,!#Ai2At!sc%!#AQ':@!#AQ$!#:H,Aw!t/&!#:8&Ay!,'}-Az!,'}4Ax!+-Q$B=!s7'|!#9_-:D!#92+B=!$e`%A~QB0g02KK!#JUMAmQ<!%Q/%!#Iq'bO2!#J_JUO2SB>!#J_7e!#J_1!#J#'<P!t>2aO2!+q#1d!sb,aQ9s!#Jc,E!sb$!#K7G<f!t6%!#K4Qg!#:k2!,q=$!tQ,e!tQ+!#K?DB>Q!sf%!#K?&!uY+c!sz,n!uY1H!uY-!#KW%!+'w0W!#K>-!#4kS!$,u&!$SY9!$wz'!$Cb1!$wdI1Q3!%Lc$!$wa~!$B~,>7!#ZU%E!#5Q3!$S<83O6!#4uI!$1?&3W!#BD&[Q1IO3f!#Y|:Mf!}5$j!#4z,5f8!#4wT!#:`%!'k}fA_!$0N,AK!'nx8!s+$`!s+$!'n]~!'n]~75Q<w!#Ez=!'`W3SB@!#Ez'NQB@O3SBAeSBBQBA!#Ez+O!sq6E!#D#$!'?o-BDO2SBE!#Ez'O!#Ez5E!#Ez>F!#EzJOfO!#Ez%OO2QBE!#Ez@!ty&GO1SBH!t~/I!#EznDQBI!#EzcCQBH!#EzWEO1QBG!#EzDE!wN-!#Ez-E!#EzIJQBF!#6^%F!#Ez1F!vs%!'{2<!'rH&Df@!#EtT!'sR/!z^%!t[3!tIFQfM!tIYO!'s}~!'s}Q!tF$!'sx~!'sxAu2E!':b$ui2v1!s1%v!s+$c!si$d!s+$!'s|C!s+$f!tcHg!sLHh!sLHi!sLHj!sLH!'sXC!sL$l!s+$m!s+$!,IV$!'s>~!'s>,i2w2IH!s2$w!s+$Af0O!t+%Ao").
Qed.

(* [comment removed for export] *)
Lemma mal0_loop : forall (np : nat) (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) bs o,
  CINV m bs o -> 4096 <= o <= 4096 * Z.of_nat np ->
  evt usegs clear_post
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 A) (Z_to_bv 64 o) (Z_to_bv 64 (A + o)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x23944) fc None m (seg_rom usegs)).
Proof.
  induction np as [|np IH]; intros until o; intros INV Ho; [exfalso; lia|].
  pose proof INV as (MI & MU & WM & BLK & ZS & K & FR & ST).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  step. step. step.
  replace (A + o + -4096) with (A + (o - 4096)) by lia.
  replace (Z_to_bv 64 (A + o)) with (Z_to_bv 64 (A + (o - 4096) + 16 * (Z.of_nat 255 + 1))) by (f_equal; change (Z.of_nat 255) with 255; lia).
  change (Z_to_bv 64 4096) with (Z_to_bv 64 (16 * (Z.of_nat 255 + 1))).
  eapply (mal0_scan 255).
  - replace (o - 4096 + 16 * (Z.of_nat 255 + 1)) with o by (change (Z.of_nat 255) with 255; lia). exact INV.
  - lia.
  - change (Z.of_nat 255) with 255. lia.
  - unfold KN. intros. eapply IH; [eassumption|]. rewrite Nat2Z.inj_succ in Ho. lia.
Qed.

(* [comment removed for export] *)
Lemma calloc_clear : forall (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) bs,
  CINV m bs n ->
  evt usegs clear_post
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 A) (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x238f8) fc None m (seg_rom usegs)).
Proof.
  intros until bs. intros INV. pose proof INV as (MI & MU & WM & BLK & ZS & K & FR & ST).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  step. rewrite (unsigned_lit n) by lia. step. if_cases C; zify_cond C.
  - (* [comment removed for export] *) eapply calloc_tail. exact INV.
  - (* [comment removed for export] *)
    step. step. step. step. step. step.
    assert (N4 : 4096 <= n).
    { rewrite Z.shiftr_div_pow2 in C by lia. change (2^12) with 4096 in C.
      destruct (Z.lt_ge_cases n 4096) as [L|G]; [exfalso; apply C; apply Z.div_small; lia| exact G]. }
    assert (ANR : 0 <= A + n < 2^64) by lia.
    rewrite (unsigned_lit (A + n)) by lia.
    rewrite (shl52_shr52 (A + n) ANR), (land_page (A + n) ANR).
    set (pm := (A + n) mod 4096). assert (PM : 0 <= pm < 4096) by (apply Z.mod_pos_bound; lia).
    replace (A + n - pm) with (A + (n - pm)) by lia.
    pose proof (blk_sub m A n bs (n - pm) pm BLK ltac:(lia) ltac:(lia) ltac:(lia)) as SUB.
    step.
    eapply evt_cut.
    { eapply (memset_callZ) with (D := A + (n - pm)) (C := 0) (N := pm); [exact SUB| exact MI| lia| lia| lia| lia]. }
    intros ms' (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m4 & -> & MU4 & WM4 & MI4 & BLK4).
    replace (ret_pc (Z_to_bv 64 0x2391c)) with (Z_to_bv 64 0x2391c) by (symmetry; rpc).
    eapply (mal0_after 0x2391c); [right; right; reflexivity| |].
    + eapply (cinv_memset m m4 bs (n - pm) pm); [| lia| lia| exact MU4| exact WM4| exact MI4| exact BLK4].
      replace (n - pm + pm) with n by lia. exact INV.
    + unfold KN. intros. eapply (mal0_loop (Z.to_nat n)); [eassumption|]. lia.
Qed.
End CLEAR.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma rheap_pres_of_munch : forall LB SP W (m m' : mem),
  munch W m m' -> wmono usegs m m' -> (forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> outside W a) ->
  rheap_pres LB SP m m'.
Proof.
  intros LB SP W m m' MU WM HO a Ha Hc. split; [| apply WM].
  apply MU. rewrite wa_unsigned by lia. exact (HO a Ha Hc).
Qed.

Theorem rcalloc_proof : rcalloc_stmt.
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s LB n lo B errv.
  intros HEAP AUXB SB ST CLO LO ERR REPL MI TP HA0 HA1 N. subst a0 a1.
  unfold RCALLOC_SYM, RCALLOC_STACK, RMALLOC_STACK, RMALLOC_REPLACED in *.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof alloc_ceiling_range as CEILR.
  assert (ERRA : errno_addr tp = 0x3d72c) by (rewrite TP; unfold errno_addr; rewrite unsigned_lit by (unfold RATP; lia); reflexivity).
  rewrite ERRA in ERR.
  assert (BLR : forall b, In b LB -> blk_addr b + blk_size b <= alloc_ceiling /\ 0 <= blk_size b /\ 0 < blk_addr b).
  { intros b Hb. destruct (RHEAP_block_range_proof _ _ _ _ HEAP Hb) as (X1 & _ & X3 & X4 & _). lia. }
  assert (CLI0 : forall a, 0 <= a < 2^64 -> rclient_addr LB (bv_unsigned sp) a -> outside [(bv_unsigned sp - 32, bv_unsigned sp)] a).
  { intros a Ha Hc. cbn. split; [|exact I]. destruct Hc as [Hc|[[Hc _]|(b' & Hb' & Hr)]]; [lia| lia|].
    destruct (BLR _ Hb'). unfold in_block in Hr. lia. }
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold implM. iprefix.
  carve_frame 32%nat ST. do 4 step.
  step. if_cases C0; zify_cond C0; [exfalso; rewrite ?unsigned_lit in C0 by lia; lia|]. clear C0.
  step. rewrite (unsigned_lit n) by lia.
  replace ((n * 1) ≫ 64) with 0 by (rewrite Z.mul_1_r, Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia).
  step. if_cases C0; zify_cond C0; [| exfalso; apply C0; reflexivity]. clear C0.
  step. rewrite (unsigned_lit n) by lia. rewrite Z.mul_1_r. step. step.
  (* [comment removed for export] *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
  assert (HEAP1 : RHEAP s LB m1).
  { eapply RHEAP_frame_proof; [exact HEAP| exact MU| exact WM|]. constructor; [left; cbn; lia| constructor]. }
  assert (AUX1 : rauxv_ok m1 B).
  { eapply rauxv_ok_frame; [exact AUXB| exact MU| exact WM|]. constructor; [| constructor]. cbn. unfold RAUXV_CELL. lia. }
  assert (SP32 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
  ihere.
  lazymatch goal with |- impl ?segs _ (?c ?st) (epost ?E) ?ms =>
    lazymatch E with (fun p => ?Q (fst p) (snd p)) => change (implM segs c st Q ms) end end.
  eapply implM_post_evt.
  { eapply (rmallocz_spec) with (B := B) (lo := lo) (errv := errv);
      [exact HEAP1| exact AUX1| rewrite SP32; lia| rewrite SP32; exact ST| exact CLO| rewrite SP32; unfold RMALLOC_STACK; lia
      | rewrite ERRA; exact ERR| exact MI| exact TP| reflexivity| lia]. }
  cbv beta. intros r s1' ms1 PO. unfold rmallocz_post in PO.
  destruct PO as (r5 & r6 & r7 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r28 & r29 & r30 & r31 & m3 & errv2
                  & -> & MI3 & ST3 & ERR3 & AUX3 & HP & FA & SO & RES).
  rewrite SP32 in ST3, HP. rewrite ERRA in ERR3.
  replace (ret_pc (Z_to_bv 64 0x238e4)) with (Z_to_bv 64 0x238e4) by (symmetry; rpc).
  (* [comment removed for export] *)
  pose proof (rheap_pres_rw_cells _ _ _ _ _ _ HP FR ltac:(left; cbn; lia)) as FR3.
  pose proof (rheap_pres_rw_cells _ _ _ _ _ _ HP REPL ltac:(right; left; cbn; unfold RLIBC, RCTX, RERRNO, RATP, RSSP_GUARD, RGOT_SSP; lia)) as REPL3.
  assert (HP0 : rheap_pres LB (bv_unsigned sp) m m3).
  { eapply rheap_pres_trans; [eapply rheap_pres_of_munch; [exact MU| exact WM| exact CLI0]|]. eapply rheap_pres_weaken; [exact HP| lia| auto]. }
  clear MU WM FR REPL ERR MI ST HEAP1 AUX1.
  destruct r as [p|].
  2:{ (* [comment removed for export] *)
    destruct RES as (-> & HEAP3).
    step. if_true.
    do 5 step. release_frame FR3 ST3 (bv_unsigned sp). step.
    apply evt_done. unfold rcalloc_post.
    do 15 eexists. exists m3, errv2. split; [reflexivity|].
    split; [exact MI3|]. split; [exact ST3|]. split; [rewrite ERRA; exact ERR3|]. split; [exact AUX3|]. split; [exact HP0|].
    split; [exact FA|]. split; [exact SO|]. split; [reflexivity| exact HEAP3]. }
  destruct RES as (A & junkA & -> & BR & HEAP3 & BLK & _ & AZJ).
  pose proof BR as (A0 & A16 & N0 & AC & AIMG).
  step. if_cases C0; zify_cond C0; [exfalso; rewrite ?unsigned_lit in C0 by lia; lia|]. clear C0.
  do 3 step. replace (sx32 (Z_to_bv 64 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  step. if_true.
  step. step.
  (* [comment removed for export] *)
  eapply evt_cut.
  { eapply (rallzerop_heap) with (s := s1') (LB := (p, A, n) :: LB) (p := p) (A := A) (n := n);
      [exact HEAP3| left; reflexivity| exact MI3| reflexivity]. }
  intros ms' (z0 & z1 & z2 & z3 & z4 & z5 & z6 & -> & VZ).
  replace (ret_pc (Z_to_bv 64 0x239c4)) with (Z_to_bv 64 0x239c4) by (symmetry; rpc).
  step. if_cases CV; zify_cond CV.
  - (* [comment removed for export] *)
    pose proof (AZJ (VZ CV)) as EJ. subst junkA.
    do 5 step. release_frame FR3 ST3 (bv_unsigned sp). step.
    apply evt_done. unfold rcalloc_post.
    do 15 eexists. exists m3, errv2. split; [reflexivity|].
    split; [exact MI3|]. split; [exact ST3|]. split; [rewrite ERRA; exact ERR3|]. split; [exact AUX3|]. split; [exact HP0|].
    split; [exact FA|]. split; [exact SO|]. exists A. split; [reflexivity|]. split; [exact BR|]. split; [exact HEAP3| exact BLK].
  - (* [comment removed for export] *)
    step.
    pose proof (blk_bytes _ _ _ _ BLK) as (_ & LJ & _).
    eapply evt_mono.
    { eapply (calloc_clear gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra s0 s1 sp F fc m3 A n lo); [exact A0| lia| lia| lia|].
      split; [exact MI3|]. split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact BLK|].
      split; [apply zsuf_init; [exact LJ| lia]|]. split; [lia|]. split; [exact FR3| exact ST3]. }
    intros ms' (y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & m4 & -> & MU4 & WM4 & MI4 & BLK4 & ST4).
    assert (CLI4 : forall a, 0 <= a < 2^64 -> rclient_addr LB (bv_unsigned sp) a -> outside [(A, A + n)] a).
    { intros a Ha Hc. cbn. split; [|exact I]. destruct Hc as [Hc|[[Hc _]|(b' & Hb' & Hr)]]; [lia| lia|].
      pose proof (heap_sep s1' [(p, A, n)] LB m3 (p, A, n) b' RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HEAP3 ltac:(left; reflexivity) Hb') as DJ.
      cbn [blk_addr blk_size fst snd] in DJ. unfold in_block in Hr. lia. }
    unfold rcalloc_post.
    do 15 eexists. exists m4, errv2. split; [reflexivity|].
    split; [exact MI4|]. split; [exact ST4|].
    split. { rewrite ERRA. eapply rw_cells_transport; [exact ERR3| exact MU4| exact WM4|]. cbn. lia. }
    split. { eapply rauxv_ok_frame; [exact AUX3| exact MU4| exact WM4|]. constructor; [| constructor]. cbn. unfold RAUXV_CELL. lia. }
    split. { eapply rheap_pres_trans; [exact HP0|]. eapply rheap_pres_of_munch; [exact MU4| exact WM4| exact CLI4]. }
    split; [exact FA|]. split; [exact SO|].
    exists A. split; [reflexivity|]. split; [exact BR|]. split; [| exact BLK4].
    eapply RHEAP_frame_proof; [exact HEAP3| exact MU4| exact WM4|].
    constructor; [| constructor]. right; right. exists (p, A, n). split; [left; reflexivity|]. cbn. lia.
Qed.
End WithCeiling0.

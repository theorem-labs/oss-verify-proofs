(*         (Part D,           ): ZI_P's resetkeep field (ZiStmtDP.inflateResetKeep_stmtP) on the concrete srep_inf (ZiRepP),
   on the set-16 PLAIN build, the twin of pc-inflate's                (the reset field is in ZiResetRP.v, as U splits
   them). inflateResetKeep stores the reset values into the state's scalars and the z_stream's counters. Made by
                              ; the plain walk differs from U's in UBSan's two alignment checks and in the order of the
   reset stores (the plain build schedules the z_stream's counter stores earlier). Every name here carries a Pr suffix. NEW.
                    , zlib 1.4: the lemmas and the post are DU/Zi/ZiResetU's 1.4 text under the name map the two
   1.3.1 twins show (                ): the 1.4 offsets, data_type := 0 (the z_stream's cell at pv + 88 is written),
   the        (b) twin relation (SEQr), is6_set_rq for the reset2 / hooked-reset proofs. The walk is the plain 1.4
   code's (               P inflateResetKeep, deflate_slow+0x4a8, 196 bytes): the same step count as U's without the two
   alignment checks; the z_stream's three counter stores now come before the wrap load. *)
(*                      (      G10, r2):     re-points, and the FORCED drop of resetkeep_P: r2 does not link
   inflateResetKeep (note in Section ResetP). The shared reset lemmas stay for inflateReset / inflateReset2. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP.   (*      ZiStmtDP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require ZiRepP ZiEndWalkP ZiEndWalkPProof ZiLawsP ZiUpdP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem ZiApiP ZiApiKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZiResetP () := KReplay.lz_vm "##tnI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3J6S8ISLayout7is_ptrs00I:!spT8ZlibSpec6zmodel<InflateState=i!s3%_state!u>/!u`24list00C!u@VLib5Frame3ivlC;!sgT4D17b2DP2Zi4IS6P;is6_scalarsC!v-r9iset_headC56Stdlib6ZArith6BinInt1Z2le!z6>Z01!s`<3add!uva6ZiRepP7IS_SIZE!t8=pow!ts@2!xW25Logic3and00!up>t!xn`7outside!tJ82eq!yu\3Mem2waK!z{A2!{C=prod!#3U-!sF81!#32F1!tSB1!uYV2E16MemRel4cell!{ZV!yY'5DPImg5psegs!tw<3nat!#5o-!sE71!}/s4HEAD!zq@3C!#6Da<codeptr_addrK!u6r7!t'&!~]?mulC!{a78eq_ind_r!~{a8ZiResetP8rk_updP!svmw!svp;is6_fupdWPrK!#46;1!#3,8or!#3,X!xx/6q_strm!#4{_=disjoint_from!xc<6of_nat!|=s7is_mode!s~wlas!t~xwrap!s~s;is_havedic!u&t8is_flags!v'wdmax!u#wcheck!t#wtotal!v$whead!u#wwbits!t#xsize!t#xhav!t#ynext!#63b8q_window!xsxold!s~w!xrw9is_length!t$woffse!#4zwextra!t#s:!v'%c!#:&u;is_dist!t&w!u,&!y5w!u,'!#4,z!w2x7is_nlen!u#xdi!#?7x!#6,v!v#$ex!t~xsan!t~xba!#>1t6is_was!}-wreq!#D9v!t%&bits!#JX74True!#U;3!#Jt+1K!#W=:!#O9<>pow_pos_nonneg!sN<:pow!sJ&!#W';:comparison!#Yz=7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vt$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula06!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Z@<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!yM@CZ!sT$Checker_sou!wY?bool!#^s>!sF$1!t@A=!t@0C!zI<4findK!~5=1!~5<2!#W[i7!#WW%I!#^V?0!#iVe:is6_layout!stf8is6_val!#7qs<iset!#6p&!#7suet!#O%x!u-+!#9{v!#mV$wrap".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ZRepP ZiRepP.   (* zsrep; srep_inf_at and its parts (the lemmas below state them unqualified) *)
Ltac hide_hPr H := let T := type of H in change (hide T) in H.   (* lia splits on every visible disjunction *)
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** IS6 has no read lemma for dmax (+28): the scalar list's seventh field *)
Lemma is6_dmaxPr : forall mem S p s, IS6P.is6_scalars mem S p s -> MemRel.cell DPImg.psegs mem (S + 32) 4 (is_dmax s).
Proof.
  intros mem S p s H. unfold IS6P.is6_scalars, IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals in H.
  cbn [MemRel.fields] in H. destruct H as (_ & _ & _ & _ & _ & _ & C & _). exact C.
Qed.

(** lwu on a sign-extended int *)
Lemma zx32_valPr : forall w, bv_unsigned (zx32 (Z_to_bv 64 w)) = w mod 2^32.
Proof.
  intros w. unfold zx32. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite (Z.mod_small ((w mod 2^64) mod 2^32) (2^64)) by (pose proof (Z.mod_pos_bound (w mod 2^64) (2^32)); lia).
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
Qed.

Lemma bv64_mod32Pr : forall w, bv_unsigned (Z_to_bv 64 w) mod 2^32 = w mod 2^32.
Proof.
  intros w. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity].
Qed.

Lemma land1_mod32Pr : forall w, Z.land (w mod 2^32) 1 = Z.land w 1.
Proof.
  intros w. change 1 with (Z.ones 1). rewrite !Z.land_ones by lia.
  rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^31); reflexivity].
Qed.

(** ** two adjacent 4-byte fields as one 8-byte cell (the code stores mode / last, flags / dmax, sane / back with one sd) *)
Lemma le_bytes_addPr : forall n k z, Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.

Lemma le8_splitPr : forall v, Z_to_le_bytes 8 v = Z_to_le_bytes 4 v ++ Z_to_le_bytes 4 (v / 2^32).
Proof.
  intros v. change 8%nat with (4 + 4)%nat. rewrite le_bytes_addPr. change (8 * Z.of_nat 4) with 32.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma rw_cells_split8Pr : forall (m : mem) A v, rw_cells psegs m A [C8 (Z_to_bv 64 v)] ->
  rw_cells psegs m A [C4 (Z_to_bv 64 v); C4 (Z_to_bv 64 (v / 2^32))].
Proof.
  intros m A v H. eapply rw_cells_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv. symmetry. apply le8_splitPr.
Qed.

Lemma rw_cells_join44Pr : forall (m : mem) A a b, rw_cells psegs m A [C4 (Z_to_bv 64 a); C4 (Z_to_bv 64 b)] ->
  rw_cells psegs m A [C8 (Z_to_bv 64 (a mod 2^32 + 2^32 * (b mod 2^32)))].
Proof.
  intros m A a b H. eapply rw_cells_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv, le8_splitPr.
  pose proof (Z.mod_pos_bound a (2^32) ltac:(lia)). pose proof (Z.mod_pos_bound b (2^32) ltac:(lia)).
  f_equal.
  - rewrite <- (Z_to_le_bytes_mod 4 (a mod 2^32 + 2^32 * (b mod 2^32)) 32) by (cbn; lia).
    rewrite <- (Z_to_le_bytes_mod 4 a 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.mod_add by lia. apply Z.mod_mod. lia.
  - rewrite <- (Z_to_le_bytes_mod 4 b 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

(** ** the scalar list after writes to a list of ranges Wr (ZiUpdP.fupdPu with a write list) *)
Fixpoint fupdWPr (Wr : list (Z * Z)) (m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: t, v' :: t' =>
      ((v' = v /\ disjoint_from Wr (A + o) (Z.of_nat w)) \/ MemRel.cell psegs m' (A + o) w v') /\ fupdWPr Wr m' A L' t t'
  | _, _, _ => False
  end.

Lemma fields_fupdWPr : forall (m m' : mem) Wr A L vs vs' size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, A <= x < A + size -> outside Wr x -> m' (wa x) = m (wa x)) ->
  fupdWPr Wr m' A L vs vs' -> 0 <= A -> A + size <= 2^64 -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' Wr A L. induction L as [|[o w] L IH]; intros vs vs' size HF HL AG HU A0 A1.
  - destruct vs; [|destruct HF]. destruct vs'; [exact I| destruct HU].
  - destruct vs as [|v vs]; [destruct HF|]. destruct vs' as [|v' vs']; [destruct HU|].
    destruct HF as [C HF]. destruct HU as [HU1 HU].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs vs' size HF HL' AG HU A0 A1)].
    destruct HU1 as [[-> D] | C']; [| exact C'].
    apply (ZRepLawsP.cell_agree m m' _ w _ C); [intros x Hx; apply AG; [lia| eapply disjoint_outside; [exact D| exact Hx]]| lia | lia].
Qed.

Lemma is6_fupdWPr : forall (m m' : mem) Wr S p s s',
  IS6P.is6_scalars m S p s -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, S <= x < S + IS_SIZE -> outside Wr x -> m' (wa x) = m (wa x)) ->
  fupdWPr Wr m' S IS6P.is6_layout (IS6P.is6_vals s p S) (IS6P.is6_vals s' p S) ->
  IS6P.is6_scalars m' S p s'.
Proof.
  intros m m' Wr S p s s' SC S0 S1 AG HU. unfold IS6P.is6_scalars, DPImg.psegs in *.
  unfold IS_SIZE, ISLayout.isl_SIZE in S1.
  exact (fields_fupdWPr m m' Wr S _ _ _ 7176 SC IS6P.is6_layout_within AG HU S0 S1).
Qed.

(** discharge a computed fupdWPr: unchanged fields by disjointness, written ones by the given cells *)
Ltac fupdW_goPr Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ];
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia]
            | right; Cs]
  end.

(** ** inflateResetKeep's model, on the state and on the z_stream (InflateApi2 at the reference variant) *)
Definition rk_updPr (s : inflate_state) : inflate_state :=
  iset_back (iset_sane (iset_next (iset_distcode (iset_lencode (iset_bits (iset_hold (iset_head (iset_dmax (iset_flags
    (iset_havedict (iset_last (iset_mode (iset_total s 0) HEAD) 0) 0) (-1)) 32768) 0) 0) 0) (CDyn 0)) (CDyn 0)) 0) 1) (-1).

(* zlib 1.4 (inflate.c l.107): strm->data_type = 0, after msg and before adler (Inflate.inflateResetKeep) *)
Definition zrkPr (s : inflate_state) (z : zstrm) : zstrm :=
  let z1 := zs_set_data_type 0 (zs_set_msg MSG_NULL (zs_set_total_in 0 (zs_set_total_out 0 z))) in
  if negb (is_wrap s =? 0) then zs_set_adler (Z.land (is_wrap s) 1) z1 else z1.

Lemma rk_modelPr : forall s z, Inflate.inflateStateCheck s = false -> InflateApi2.inflateResetKeep_m s z = (rk_updPr s, zrkPr s z, Z_OK).
Proof. intros s z CK. unfold InflateApi2.inflateResetKeep_m, Inflate.inflateResetKeep. rewrite CK. reflexivity. Qed.

(** the projections through rk_updPr *)
Ltac rkpPr := unfold rk_updPr; cbn [iset_back iset_sane iset_next iset_distcode iset_lencode iset_bits iset_hold iset_head iset_dmax
  iset_flags iset_havedict iset_last iset_mode iset_total
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits].

(** SEQ across the reset: every live predicate is off at HEAD, the rest is the core tuple and WDW *)
Lemma seq_rkPr : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (rk_updPr s1) (rk_updPr s2).
Proof.
  intros s1 s2 SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & WA & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; rkpPr; injection E; intros; congruence|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; intros [H|H]; discriminate H|].   (* F1: the length premise is a disjunction *)
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [intros H; exfalso; revert H; rkpPr; vm_compute; discriminate|].
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  split; [rkpPr; unfold LENLENS, HEAD; intros H; lia|].
  split; [rkpPr; unfold CODELENS, HEAD; intros H; lia|].
  split; [rkpPr; intros _ i Hi; lia|].
  split; [exact WD|].
  (* SEQ respec: the have-in-SYNC conjunct is off at HEAD *)
  split; [| intros H; exfalso; revert H; rkpPr; vm_compute; discriminate].
  unfold InflateIeq.WDW in *. destruct WDW as (W1 & _ & W3). split; [exact W1|]. split; [reflexivity| exact W3].
Qed.

(** walk a conjunction hypothesis and the goal's in step (ZiUpdP.conj_mapPu, with a computed fallback) *)
Ltac conj_map2Pr H :=
  lazymatch type of H with
  | ?A /\ ?B => let H1 := fresh in let H2 := fresh in destruct H as [H1 H2];
      split; [first [exact H1 | lia | (vm_compute; reflexivity) | (vm_compute; split; discriminate)] | conj_map2Pr H2]
  | _ => first [exact H | lia | (vm_compute; reflexivity)]
  end.

Lemma isk_ranges_rkPr : forall s, isk_ranges s -> isk_ranges (rk_updPr s).
Proof. intros s RG. unfold isk_ranges in *. rkpPr. unfold HEAD, SYNC. conj_map2Pr RG. Qed.

Lemma isk_inv_rkPr : forall s S W, isk_inv s S W -> isk_inv (rk_updPr s) S W.
Proof. intros s S W IV. exact IV. Qed.

(** ** the z_stream after writes to its counters (total_in / total_out / msg / data_type / adler), the rest untouched.
    zlib 1.4: the reset also stores data_type (pv + 88), so its cell is a premise at m' like the other four. *)
Lemma zsrep_updPr : forall (m m' : mem) pv S z z'' Wr,
  zsrep m pv S z ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) ->
  (forall x, pv <= x < pv + 16 \/ pv + 24 <= x < pv + 40 \/ pv + 56 <= x < pv + 88 \/ pv + 104 <= x < pv + 112 -> outside Wr x) ->
  rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 (zs_total_in z''))] ->
  rw_cells psegs m' (pv + 40) [C8 (Z_to_bv 64 (zs_total_out z''))] ->
  (exists ma, ZRepP.zmsgP (zs_msg z'') = Some ma /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)]) ->
  rw_cells psegs m' (pv + 88) [C4 (Z_to_bv 64 (zs_data_type z''))] ->
  rw_cells psegs m' (pv + 96) [C8 (Z_to_bv 64 (zs_adler z''))] ->
  0 <= zs_total_in z'' < 2^64 -> 0 <= zs_total_out z'' < 2^64 -> 0 <= zs_adler z'' < 2^64 ->
  -2^31 <= zs_data_type z'' < 2^31 ->
  zsrep m' pv S z''.
Proof.
  intros m m' pv S z z'' Wr ZS AG OUT TI TO MS DTC AD R1 R2 R3 R4.
  destruct ZS as (CST & CZA & CZF & COP & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & _ & _ & _ & _ & PV0 & PV8 & PVH).
  assert (AGR : forall A n cs, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = n -> 0 <= A -> A + n <= 2^64 ->
                  (forall x, A <= x < A + n -> outside Wr x) -> rw_cells psegs m' A cs).
  { intros A n cs H En A0 A1 HO. eapply ZRepLawsP.rw_cells_agree; [exact H|]. intros x Hx. apply AG; [lia| apply HO; lia]. }
  unfold zsrep, zsrep_hz.
  split; [eapply AGR; [exact CST| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact CZA| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact CZF| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [eapply AGR; [exact COP| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
  split; [exact TI|]. split; [exact TO|].
  split; [exact DTC|].
  split; [exact AD|]. split; [exact MS|].
  split.
  { exists ni, ai, no, ao, rs.
    split; [eapply AGR; [exact CNI| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
    split; [eapply AGR; [exact CAI| cbn; reflexivity| lia| lia| intros x Hx; cbn in Hx; apply OUT; lia]|].
    split; [eapply AGR; [exact CNO| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]|].
    split; [eapply AGR; [exact CAO| cbn; reflexivity| lia| lia| intros x Hx; cbn in Hx; apply OUT; lia]|].
    eapply AGR; [exact CRS| cbn; reflexivity| lia| lia| intros x Hx; apply OUT; lia]. }
  repeat split; lia.
Qed.

(** ** srep_inf_at after writes to a list of ranges (the struct's scalars and the z_stream's), with a new z_stream
    and a new header witness given by the caller (ZiUpdP.srep_inf_at_updPu for several writes) *)
Lemma srep_inf_at_updWPr : forall (m m' : mem) L HA pv z z' s s2 S W h h' Wr,
  srep_inf_at m L HA pv z s S W h ->
  (forall x, 0 <= x < 2^64 -> outside Wr x -> m' (wa x) = m (wa x)) -> wmono psegs m m' ->
  (forall x, S + 168 <= x < S + 7160 -> outside Wr x) ->
  (W <> 0 -> forall x, W <= x < W + arr_len (is_window s) -> outside Wr x) ->
  zsrep m' pv S z' -> gzh_addr HA (is_head s2) h' ->
  IS6P.is6_scalars m' S (ISLayout.ISP pv W) (iset_head s2 h') ->
  is_lens s2 = is_lens s -> is_work s2 = is_work s -> is_codes s2 = is_codes s -> is_window s2 = is_window s ->
  is_self_blk s2 = is_self_blk s -> is_window_blk s2 = is_window_blk s ->
  isk_ranges s2 -> isk_inv s2 S W ->
  srep_inf_at m' L HA pv z' s2 S W h'.
Proof.
  intros m m' L HA pv z z' s s2 S W h h' Wr SAt AG WM OA OW ZS' GZ SC2 ELN EWK ECD EWN ESB EWB RG2 IV2.
  destruct SAt as (ZS & _ & SC & ARR & WN & RG & BLK & WRb & APt & IV).
  pose proof IV as (S8 & SLO & SHI & WE & WP & _).
  unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA, DPImg.psegs in ARR, WN.
  destruct ARR as (LN & WK & CD).
  unfold isk_apart in APt. unfold IS_SIZE, ISLayout.isl_SIZE in *.
  assert (AGA : forall x, S + 168 <= x < S + 168 + 6992 -> m' (wa x) = m (wa x)) by (intros x Hx; apply AG; [lia| apply OA; lia]).
  pose proof WRb as (WS & WW & WZ).
  unfold srep_inf_at, srep_inf_at_hz. repeat match goal with |- _ /\ _ => split end.
  - exact ZS'.
  - exact GZ.
  - exact SC2.
  - unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA, DPImg.psegs.
    rewrite ELN, EWK, ECD. split; [|split].
    + eapply ZRepLawsP.cells_agree_in; [exact LN | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact WK | exact AGA | lia | lia | lia | lia | right; cbn; lia].
    + eapply ZRepLawsP.cells_agree_in; [exact CD | exact AGA | lia | lia | lia | lia | right; cbn; lia].
  - unfold DPImg.psegs. rewrite EWN. intros WNZ. destruct (WP WNZ) as (WB1 & WLEN & WLO & WHI).
    eapply ZRepLawsP.cells_agree_in with (lo := W) (len := arr_len (is_window s));
      [exact (WN WNZ) | intros x Hx; apply AG; [lia| apply (OW WNZ); lia] | lia | lia | lia | lia |].
    destruct (Z_le_gt_dec (arr_len (is_window s)) 0); [left; lia| right; cbn; lia].
  - exact RG2.
  - unfold isk_blocks, isk_blocks_hz. rewrite ESB, EWB, EWN. exact BLK.
  - unfold isk_wr. rewrite EWN. split; [| split].
    + eapply wr_at_transport; [exact WS| exact WM].
    + intros WNZ. eapply wr_at_transport; [exact (WW WNZ)| exact WM].
    + eapply wr_at_transport; [exact WZ| exact WM].   (* isk_wr r7: the z_stream *)
  - unfold isk_apart. rewrite EWN. exact APt.
  - exact IV2.
Qed.

(** ** the scalars after inflateResetKeep's writes (Wr = its seven ranges in the struct), from the cells at m'.
    zlib 1.4 offsets: mode 8, last 12, havedict 24, flags 28, dmax 32, total 48, head 56, hold 96, bits 104,
    lencode 120, distcode 128, next 160, sane 7160, back 7164. wrap (16), reqwrap (20), reqbits (64), wbits (68) are
    outside Wr: inflateResetKeep does not write them. *)
Lemma is6_set_rkPr : forall (m m' : mem) S p s h Wr,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, S <= x < S + IS_SIZE -> outside Wr x -> m' (wa x) = m (wa x)) ->
  Wr = [(S + 8, S + 16); (S + 24, S + 36); (S + 48, S + 64); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
        (S + 7160, S + 7168)] ->
  MemRel.cell psegs m' (S + 8) 4 HEAD -> MemRel.cell psegs m' (S + 12) 4 0 ->
  MemRel.cell psegs m' (S + 24) 4 0 -> MemRel.cell psegs m' (S + 28) 4 (-1) -> MemRel.cell psegs m' (S + 32) 4 32768 ->
  MemRel.cell psegs m' (S + 48) 8 0 -> MemRel.cell psegs m' (S + 56) 8 0 -> MemRel.cell psegs m' (S + 96) 8 0 ->
  MemRel.cell psegs m' (S + 104) 4 0 ->
  MemRel.cell psegs m' (S + 120) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 128) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegs m' (S + 7160) 4 1 -> MemRel.cell psegs m' (S + 7164) 4 (-1) ->
  IS6P.is6_scalars m' S p (iset_head (rk_updPr s) 0).
Proof.
  intros m m' S p s h Wr SC S0 S1 AG EW C8 C12 C24 C28 C32 C48 C56 C96 C104 C120 C128 C160 C7160 C7164. subst Wr.
  eapply is6_fupdWPr; [exact SC| exact S0| exact S1| exact AG|].
  unfold IS6P.is6_layout, IS6P.is6_vals, ISLayout.isl_layout, ISLayout.isl_vals. cbn [fupdWPr].
  fupdW_goPr ltac:(first [exact C8| exact C12| exact C24| exact C28| exact C32| exact C48| exact C56| exact C96
                        | exact C104| exact C120| exact C128| exact C160| exact C7160| exact C7164]).
Qed.

(** ** inflateReset = the window counters to 0, then inflateResetKeep (Inflate.inflateReset) *)
Definition rw_updPr (s : inflate_state) : inflate_state := iset_wnext (iset_whave (iset_wsize s 0) 0) 0.

Lemma r_modelPr : forall s z, Inflate.inflateStateCheck s = false -> InflateApi2.inflateReset_m s z = (rk_updPr (rw_updPr s), zrkPr s z, Z_OK).
Proof.
  intros s z CK. assert (CK' : Inflate.inflateStateCheck (rw_updPr s) = false) by exact CK.
  rewrite <- (rk_modelPr (rw_updPr s) z CK'). unfold InflateApi2.inflateReset_m, InflateApi2.inflateResetKeep_m, Inflate.inflateReset.
  rewrite CK. reflexivity.
Qed.

Lemma seq_rwPr : forall s1 s2, InflateIeq.SEQ s1 s2 -> InflateIeq.SEQ (rw_updPr s1) (rw_updPr s2).
Proof.
  intros s1 s2 SQ. unfold InflateIeq.SEQ, InflateIeq.SEQX in *.
  destruct SQ as (E & C & LL & LO & WA & LE & LB & LD & LY & A1 & A2 & A3 & A4 & LN & CL & CD & WD & WDW & HVo).
  split; [unfold InflateIeq.icoreq in *; unfold rw_updPr; cbn [iset_wnext iset_whave iset_wsize
    is_mode is_last is_wrap is_havedict is_flags is_dmax is_total is_head is_wbits is_wsize is_whave is_wnext
    is_window_blk is_hold is_bits is_lencode is_distcode is_next is_sane is_back is_self_blk is_reqwrap is_reqbits]; injection E; intros; congruence|].
  split; [exact C|]. split; [exact LL|]. split; [exact LO|]. split; [exact WA|]. split; [exact LE|]. split; [exact LB|]. split; [exact LD|].
  split; [exact LY|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  split; [exact LN|]. split; [exact CL|]. split; [exact CD|].
  split; [intros i Hi; exfalso; change (is_whave (rw_updPr s1)) with 0 in Hi; lia|].
  (* SEQ respec: mode and have are kept *)
  split; [| unfold rw_updPr; cbn [iset_wnext iset_whave iset_wsize is_mode is_have]; exact HVo].
  unfold InflateIeq.WDW in *. destruct WDW as (W1 & W2 & _ & _ & _ & W6).
  unfold rw_updPr. cbn [iset_wnext iset_whave iset_wsize is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window].
  split; [exact W1|]. split; [exact W2|]. split; [lia|]. split; [lia|]. split; [intros H; exfalso; apply H; reflexivity|].
  destruct (is_window_blk s1); [destruct W6 as (W6 & _); split; [exact W6| left; reflexivity]
                                | destruct W6 as (_ & W6); split; [reflexivity| exact W6]].
Qed.

Lemma isk_ranges_rwPr : forall s, isk_ranges s -> isk_ranges (rw_updPr s).
Proof.
  intros s RG. unfold isk_ranges in *. unfold rw_updPr. cbn [iset_wnext iset_whave iset_wsize
    is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
    is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
    is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits]. conj_map2Pr RG.
Qed.

Lemma isk_inv_rwPr : forall s S W, isk_inv s S W -> isk_inv (rw_updPr s) S W.
Proof.
  intros s S W (I1 & I2 & I3 & I4 & I5 & _). unfold isk_inv.
  split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|]. split; [exact I5|].
  split; [left; reflexivity|]. split; intros H; exfalso; apply H; reflexivity.
Qed.

(** the scalars after the pure inflateReset's writes: inflateResetKeep's seven ranges and the window counters
    (wsize 72, whave 76, wnext 80) *)
Lemma is6_set_rPr : forall (m m' : mem) S p s h Wr,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, S <= x < S + IS_SIZE -> outside Wr x -> m' (wa x) = m (wa x)) ->
  Wr = [(S + 8, S + 16); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136);
        (S + 160, S + 168); (S + 7160, S + 7168)] ->
  MemRel.cell psegs m' (S + 8) 4 HEAD -> MemRel.cell psegs m' (S + 12) 4 0 ->
  MemRel.cell psegs m' (S + 24) 4 0 -> MemRel.cell psegs m' (S + 28) 4 (-1) -> MemRel.cell psegs m' (S + 32) 4 32768 ->
  MemRel.cell psegs m' (S + 48) 8 0 -> MemRel.cell psegs m' (S + 56) 8 0 ->
  MemRel.cell psegs m' (S + 72) 4 0 -> MemRel.cell psegs m' (S + 76) 4 0 -> MemRel.cell psegs m' (S + 80) 4 0 ->
  MemRel.cell psegs m' (S + 96) 8 0 -> MemRel.cell psegs m' (S + 104) 4 0 ->
  MemRel.cell psegs m' (S + 120) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 128) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegs m' (S + 7160) 4 1 -> MemRel.cell psegs m' (S + 7164) 4 (-1) ->
  IS6P.is6_scalars m' S p (iset_head (rk_updPr (rw_updPr s)) 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiResetP ()) [] "#-#qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1O1g002;Q10Q11Q15O1!sU%9pB1!t4$:Q1:g002]S1;g003;g004EQ!s3$5eS1<g006ES1=!sp$7FS1>f6f4f3g008US1?f2f1O2O4g009oS1@g00:KS1Af5O2Q!s5%iS1Bf6g00;FS1CO2g00<Sg00=0S1D!uC$!u;&EQ1DQ18O1S1FO2S1GO2!tX%=NS1HQ1@f8f0!sf$=iS1If0Q1Bf8Q1CO2O2!s>$>ES1Jf5f1!s4$?JS1KQ19f;g00?dS1Lf2O1O1f<Q!s1'O3!v$%!s+%i201xpB1120Q1KQ1<Q1=O1f4g00@bS1Mg00ABS1NQ1;Q1;O2S1Og00AbS1P!s9%!t_&D!w1$S1QO2!s8,!w_$RO2O4Q1MQ1OQ!s[5!xI,BBS1S!v7+TO1S1UO1S1VO1S1W!s}/!sZ%SQ!xq%XO1S1YO1S1ZO1S1[!t=C!sv$\O1S1]!s{+F!s[C!t%$^O1S1_!tX8!s++!u5&`O1S1aO1S1b!s7%cO1S1d!t5C\!sS%e!t28SQ!v4%fO1S1g!{>'h!v}G!sf'!v~,i!sf%!s3%j!t>5!sY%!xA$k!sK%l!s,%m!t>I2Q!uu%nO1S1oO1S1p!sf%q!t:2c!s=%r!u=R!s%%g!u</s!s1,t!uG8!s%8iO1S1uO1S1vO1S1wO1S1x!s},!sv%y!~N&BgS1zQ1OO1S1{O3!s$3g00CGS1|g00DIS1}f:Q1Bf9Q1Q!}S$EPS1~Q!s%'g00Eo!t1+20g00FNO5Q1|Q1}f!us$:!u6$UO1S21O2Q20Q1A!sH+<Q1Bf;Q!|%$!s@1=Q1Bf<!sb$vO1S22!sH$g00GcS23!xq%!sR'>Q1Bf=!sR$7O1S24!st&!vVA8O1S25!vD1!s$$!s}'?Q1Bf>Q!|q%!uj,Q20!uh,6!u&/@Q1Bf?!tF$wO1S27O2Q!sH1AQ1Bf@Q!}7$!uf1BQ1BfA!|;1XO1S28!t7%9O1S2:!s]4CQ1BfB!s]$pO1S2;!sH4DQ1BfCQ!}F$!t[1EQ1BfD!vE1f!uQ,<!sq4FQ1BfEQ!|y$26g00HAS2=!sg'S!v}1!s55Y!t$'>!w94!s=$?!spE!u}%@!sf9AfEg00INS2BQ1AO1O4!u0+GQ1BfFQ1DQ25O1S2C!v'%2=Q2?Q2AfFQ!sZ5HQ1BfGQ!~K$26Q1B!s6&D!ti4SQ!#5x$!t[/D!|<$JhS2!#;e$4O1S2FQ1AO2O2!t2+IQ1BfHQ!~J$!zp&!{?/JQ1BfI!y'1!#3$+2G!s\%!{u+g00KE!#;E&!#465JQ!#:y&JQ!#:q;JQ!#:G&JQ!#:#;J!{|&!s0$F!sK=_!sK+d!sK=e!sK+h!sK=j!sK+m!sK=q!sK+r!sK=t!sK+y!sK%!#5[3!va,;Q!#@O$Lf0O2Q!#@J&L!#@J'Q1J!#B$$Q!#@@$O!#@0'S2HfP!#@>9!#@9&>fMfLfKQ1?g00KcS2Ig00M3S2JfJO1O1!yD%4i212AG!s[$1i222WrpB0122!tm,K!tm0K!tm/!uz6L!xu+L!xu=L!xu+L!xu=L!xu+L!xu=L!xu+L!xu=L!xu+L!xu=L!xu+L!xu=L!xu+L!xu=L!xu+L!xu=!xF-N!x8+Q2H!x;7g00NCfMfL!t;6K!w6$S2K!s3&RO2S2L!tf8K!w<$S2M!s3&[O2S2N!sQ;]O2S2O!s3&FO2S2P!sQ;_O2S2Q!s3&dO2S2R!sQ;eO2S2S!s3&hO2S2T!sQ;jO2S2U!s3&mO2S2V!sQ;qO2S2W!s3&rO2S2X!sQ;tO2S2Y!s3&yO2S2Z!wf8S2[fKfJQ1?fIfHO2S2\Q1?Q2IQ2JfI!|O+S2]fFfEfDf0g00OVS2^g00P1S2_!|M$K!#Ks$PKS2`fJO1Q!s,%O3S2ag00QRS2bQ2[!t^&!sw$cg00R]S2dQ26O1S2eO3S2fO2S2g!#7`%LQ2cQ26!sr'5S2hO2Q1HQ!tC1S=S2iQ2]O1S2jQ2iQ2\O1S2kO3Q!tC%2KQ2dQ20O1S2lO3O2S2m!t1,KQ20Q2jO5S2nO2S2o!t05TUS2p!t0&qQ2p!t0&r!t0+!uM$21O2S2sQ!t2't!t2,s!t2$qO5S2uO2S2v!t25UmS2w!t2&xQ2w!t2&yO3S2z!u?'L!t'$S2{O2S2|!t-,L!t-$xO5S2}O2S2~!t-5WES30!t-%31Q30!t-%32!vD,M!u0'33!t$,MQ20Q31O5S34O2S35!t$5XaS36!t$&7Q36!t$&8!v<22O2S39!t2+:!t2+39!t2$7O5S3;O2S3<!t25Z:S3=!t2&>Q3=!t2&?!t22!tq$@!t2+A!t2,@!t2$>O5S3BO2S3C!t25[RS3D!t2&EQ3D!t2&FO3S3G!t5/1DQ1oO1S3HO2S3IQ!zy$3JO2S3K!t@,IQ26Q3EO5S3LO2S3M!t@5\kS3N!t@&OQ3N!t@&P!wZ,O!t'$O2S3Q!wZ,O!t$$OO5S3RO2S3S!t$5^DS3T!t$&UQ3T!t$&V!vN27O2S3W!t2+X!u4,W!t2$UO5S3YO2S3Z!t25_\S3[!t2&\Q3[!t2&]O3S3^!vN3lO1S3_O2S3`!{&%3aO2S3b!t@,`!wh$\O5S3cO2S3d!t@5a5S3e!t@&fQ3e!t@&g!vN,Q!xj+h!vN,Q!t$$fO5S3iO2S3j!t$5bNS3k!t$&lQ3k!t$&m!vN2:O2S3n!t2+o!u4,n!t2$lO5S3pO2S3q!t25cgS3r!t2&sQ3r!t2&t!t22!{i$u!t2+v!t2,u!t2$sO5S3wO2S3x!t25e@S3yfJO1Q!s,%O3S3z!wR3!#HH-`!#H>,3{O2S3|!{6&}O2S3~!tL,|!y$$!s|%5S40O2S41!tP5fIS42!u\%43Q42!u\%44!wj,S!z-'45!wj,SQ26Q43O5S46O2S47!t$5gaS48!t$&9Q48!t$&:!v^2<O2S4;!v^'4<!t2+4;Q20Q49O5S4=O2S4>!t25i9S4?!t2&@Q4?!t2&AO3S4B!u7'T!{$%4CO2S4D!u:,T!t-$@O5S4EO2S4F!t-5jSS4G!t-&HQ4G!t-&IO3S4J!wn3xO1S4KO2S4!#8F%4MO2S4N!uH,L!t@$HO5S4OO2S4P!t@5kmS4Q!t@&RQ4Q!t@&SO3S4T!y09SQ1u!y'+4UO2S4V!tO&WO2S4!#3,+4V!tO$RO5S4YO2S4!#3,2!#P++Kg00mFS4!#38$O4S4\!sC-Q4!#3E$O4S4]!yA,U!yA+^!w,,U!yA$\O5S4_O2S4`!tB@naS4a!tB+b!tB0a!tB+c!y[2!xI$d!tL+e!uh,d!tL$bO5S4fO2S4g!w9410=S4h!w9&iQ4h!w9&jO3S4k!uQ'!vp'lO2S4!#?u,!vp%iO5S4nO2S4!#?u411XS4!#?u%4qQ4!#?u%4rO3S4s!xA<k!xA,tO2S4!#3i$S4vO2S4w!uW,u!tO$qO5S4xO2S4y!tO534S4z!tO&{Q4z!tO&|O3S4}!tO6^!tE%~O2S50!tE%51O2S52!tE+50!tE${O5S53O2S54!tE54MS55!tE%56Q55!tE%57O3S58!tE22>O1S59O2S5:!t@&;O2S5!~m,5:Q20Q56O5S5=O2S5!~m515eS5!~m&5@Q5!~m&5AO3S5B!t@3@O1S5CO2S5D!t@&EO2S5F!t@,D!t@$@O5S5GO2S5H!t@57>S5I!t@&JQ5I!t@&KO3S5L!xJ;!#]v$!w'$5MO2S5N!tO&OO2S5P!tO,N!tO$JO5S5QO2S5R!|I3!#Z?$KQ2DO2S5SQ2EQ2Fg018VS5!#?6$O2O2S5UQ1BQ!sF'Q5!#?F$!sA%!#?J+2!#?@'5W!{G,WQ26Q5UO5S5XO2S5Y!u{59nS5Z!u{&[Q5Z!u{&\!t$,Y!#8-&5]!t$,Y!uT$[O5S5^O2S5_!t$5;FS5`!t$&aQ5`!t$&b!~]2!wd$c!t2+d!v`,c!t2$aO5S5eO2S5f!t25<^S5g!t2&hQ5g!t2&iO3S5j!u7'Z!wh&kO2S5l!u:,Z!t-$hO5S5mO2S5n!t-5>5S5o!t-&pQ5o!t-&qO3S5r!y93nO1S5sO2S5t!t@&uO2S5!#?<+5t!t@$pO5S5wO2S5!#?<41?PS5y!t@&zQ5y!t@&{O3S5|!uH'P!t-&}O2S5!#>v+2P!t-$zO5S60O2S61g01@kS62O2S63O2S64O2S65O2S66O2S67O2S68O2S69O2S6:O2S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6PO2S6QO2S6RO2g01AGS6SQ2gQ2hQ2^Q2aQ2fg01AaS6TQ1;!#QR&2!sC$_Q1@Q1BQ2cQ2eO2S6UQ2KO2Q1@Q2LQ2c!#\=$!v|%@Q6UQ2M!sD&N!sD&S6V!sG1O!sG&P!sG+W!sG1Q!sG&R!sG+X!sG1S!sG&T!sG+Y!sG1U!sG&V!sG+Z!sG1W!sG&X!sG+[!sG1Y!sG&Z!sG+\Q!xN%]O2S6^O2S6_O2S6`O2S6aO2S6b!v|$B;Q1E!#Ym$6cQ1IQ1AQ1!x$$d!vi$A!sB$!s?'GO2!#}R%6e!s/'f!sN'!s\$gQ6!s}$c!s}%f1O3pB0000i232HapB0123S6hQ!sP$!sa'!s~+pB1!sF$if1Q6Tg01CGg01Cm!t/'O2Q6deO1S6jQ6eQ1;Q1zg01DNS6kO1Q1<Q6kO1g01E:Q1;f1O2S6lg01EXS6mQ1;!sB$F6S6ng01FZS6o!s;'GES6pg01GdS6qQ6qg01HDS6rg01HdS6sQ!sQ&Q6pQ!sG$Q!sB$IHS6t!}Z%J3S6uQ1;Q!s+$g01JV!to$!|p$vg01K9S6w!s9$AO2O3S6xQ!s6&!{U$yO3S6zg01K\S6{!sl%Q6vQ!s?%|O4g01LCS6}O7Q!t^9Q!tY$!s`-!t+%R!t<%~Q6{Q6xO4Q6}O7O7g01Lc!sm,rO2S70g01MEf0f2!wE%N7S71g01NWS7!|I$KQ!s6$O7f0f2O2Q72O3dg01Oc!uO%f1O3O4S73i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!y7$7!~6$!~&'1Bf0!#]H$74!vI%75!s;&!s3$6!{b%!s8%RO2S77Q74O2!yj$127f0fOO1i287__arith!t@$8i299__sat7166!s9$9i2:!s9+5!s9$:!s?%Q2^Q6VQ6bQ6cQ6fQ6hQ6iQ!zB-Q!z=/Q6lQ!z+&Q6n!wo9!x-@zQ!xn0!x4%W!x4$78!x-&!xqQ[!sc%9!xq2Q70Q73!wi%!w]%!wT%!wL3!w7+WO2S7:!w7/[O2S7;!w76!w+%!v^%!vj4WQ6a!vj~!vjC]!v,%<!vjXF!sc%=!vjc]O2S7>!vj/FO2S7?!vjSXQ6`!vj~!vjC_!v,%@!vjXd!sc%A!vjc_O2S7B!vj/dO2S7C!vjSYQ6_!vj~!vjCe!v,%D!vjXh!sc%E!vjceO2S7F!vj/hO2S7G!vjSZQ6^!vj~!vjCj!v,%H!vjXm!sc%I!vjcjO2S7J!vj/mO2S7K!vjS[Q6]!vj~!vjCq!v,%L!vjXr!sc%M!vjcqO2S7N!vj/rO2S7O!vjS\Q62!vj~!vjCt!v,%P!vjXy!sc%Q!vjctO2S7R!vj/yO2S7S!vjNg01PBS7TO4!s$1Q2feO4O3Q2^Q2oQ6Rg01P^S7UQ2mQ2nfA!sA&vQ6QQ7UQ2tQ2uf@!s<&~Q6PQ6SQ2|Q2}!s8$zQ2{Q!#OQ%y!#OM2LQ2lO2S7V!#OM/LO!#OM/7V!#OM/!sD$S7W!sG1!#OM,!sG&X!sG1!#OM,!sG&Y!sG1!#OM,!sG&Z!sG1!#OM,!sG&[!sG1!#OM,!sG&\!sG1!#OM,!sG&]!#OM$7^O2S7_O2S7`O2S7aO2S7bO2S7cO!{S~!{S/!zh%~!zh&2FO2S7dO3S7e!zk$|!{VI!#Kk$~!{@T1BQ77!tD&fQ!#J2&77Q77!~{O7WQ7c!vN~!vN,!v5%!#IEI!#I/%!v5U7fQ!#H}&7;!v&SXQ7b!v&~!v&4!#H]H!#HG%!v&Y!#H=%7?!v&SYQ7a!v&~!v&4!#GuH!#G_%!v&Y!#GU%7C!v&SZQ7`!v&~!v&4!#G5H!#Fw%!v&Y!#Fm%7G!v&S[Q7_!v&~!v&4!#FMH!#F7%!v&Y!#F,%7K!v&S\Q7^!v&~!v&4!#EeH!#EO%!v&Y!#EE%7O!v&S]!#E;~!#E;-!v&&!#D}H!#Dg%!v&Y!#D]%7S!v&O!#DN6{!#DN'35Q6OQ7UQ33Q34f?!s<&<Q6N!s<$:Q3;f>!s<&CQ6M!s<$AQ3Bf=!s<&MQ6LQ6SQ3KQ3L!s8$GQ3J!#D_%3F!#D_1!$8:$2S7g!#D_-3I!#D_1g!#D_-!sD%S7h!sG1!#D_+!sG'i!sG1!#D_+!sG'j!sG1!#D_+!sG'k!sG1!#D_+!sG'l!sG1!#D_+!sG'm!sG1!#D_+!sG'n!#D_%oO2S7pO2S7qO2S7rO2S7sO2S7t!#D_~!#D_4!#LO03H!#LO$u!#il$7v!#DjS7u!#DjV1Bf0!tK$S7w!#g}%x!#Dt/w!~\PhQ7t!~\~!~\-v!#DtS!v?V7x!#Dt/!v&QiQ7s!v&~!v&4!#DtN!v&Z!#Dt,!v&QjQ7r!v&~!v&4!#DtN!v&Z!#Dt,!v&QkQ7q!v&~!v&4!#DtN!v&Z!#Dt,!v&QlQ7p!v&~!v&4!#DtN!v&Z!#Dt,!v&QmQ7o!v&~!v&4!#DtN!v&Z!#Dt,!v&Qn!#Dt~!#Dt/v!#DtS!v&Z!#Dt,w!#Dt^3J!#Dt+SQ6KQ7UQ3QQ3Rf<!s<&ZQ6J!s<$XQ3Yf;!s<&dQ6IQ6SQ3bQ3c!s8$^Q3a!#D^&]!#D^2`!#b?%y!#D^/`!#D^1y!#D^/!sD$S7z!sG1!#D^,!sG&{!sG1!#D^,!sG&|!sG1!#D^,!sG&}!sG1!#D^,!sG&~!sG1!#D^,!sG%80!sG1!#D^,!sG&1!#D^$8!s'$3O2S84O2S85O2S86O2S87!#D^~!#D^C!#yt$88Q7dO3S89!#D^S88!#D^\_O2S8:!#bT$8;!#D^-8:!~FPzQ87!vc~!vc,!v?%!#D^O!v?V8;!#D^-!v&R{Q86!v&~!v&4!#D^N!v&Z!#D^+!v&R|Q85!v&~!v&4!#D^N!v&Z!#D^+!v&R}Q84!v&~!v&4!#D^N!v&Z!#D^+!v&R~Q83!v&~!v&4!#D^N!v&Z!#D^+!v&Q80Q82!v&~!v&4!#D^N!v&Z!#D^+!v&R1!#D^~!#D^-!v&&!#D^N!v&Z!#D^+!v&N!#D^6a!#D^+jQ6HQ7UQ3hQ3if:!s<&qQ6G!s<$oQ3pf9!s<&xQ6F!s<$vQ3wf8!s<%41Q6EQ6SQ3~Q40!sN$zQ3}!#Dt&y!$P`5!$k\$2S8<!#Dx/|!#Dx08<!#Dx/!sD$S8=!sG1!#Dx,!sG&>!sG1!#Dx,!sG&?!sG1!#Dx,!sG&@!sG1!#Dx,!sG&A!sG1!#Dx,!sG&B!sG1!#Dx,!sG&C!#Dx%DO2S8EO2S8FO2S8GO2S8HO2S8I!#Dx~!#DxC{!#Dx$J!#bX$8K!#DxTJ!#Dx\{O2S8!%3X$S8M!#Dx/L!~`P=Q8I!~`~!~`-K!#DxT!v?U8M!#Dx/!v&Q>Q8H!v&~!v&4!#DxO!v&Y!#Dx,!v&Q?Q8G!v&~!v&4!#DxO!v&Y!#Dx,!v&Q@Q8F!v&~!v&4!#DxO!v&Y!#Dx,!v&QAQ8E!v&~!v&4!#DxO!v&Y!#Dx,!v&QBQ8D!v&~!v&4!#DxO!v&Y!#Dx,!v&QC!#Dx~!#Dx/K!#DxT!v&Y!#Dx,L!#Dx_}!#Dx'47Q6DQ7UQ45Q46f7!s<&>Q6C!s<$<Q4=f6!s<&FQ6BQ6SQ4DQ4E!s8$BQ4C!#Db%4A!$Eq2T!#bX$8N!$Eq/T!#D^1N!$Eq/!sD$S8O!sG1!$Eq,!sG&P!sG1!$Eq,!sG&Q!sG1!$Eq,!sG&R!sG1!$Eq,!sG&S!sG1!$Eq,!sG&T!sG1!$Eq,!sG&U!#D^%VO2S8WO2S8XO2S8YO2S8ZO2S8[!#D^~!#D^37E!#bB%\!#DHS7E!#DHV7G!#b8%]!$#p/G!}~POQ8[!}~~!}~-\!#D>S!v5V8]!$#p/!v&QPQ8Z!v&~!v&4!$#pO!v&Y!$#p,!v&QQQ8Y!v&~!v&4!$#pO!v&Y!$#p,!v&QRQ8X!v&~!v&4!$#pO!v&Y!$#p,!v&QSQ8W!v&~!v&4!$#pO!v&Y!$#p,!v&QTQ8V!v&~!v&4!$#pO!v&Y!$#p,!v&QU!#D>~!#D>/\!#D>S!v&Z!$#p,G!#D>^4C!#D>+PQ6AQ6SQ4NQ4O!s8$JQ4M!#Cj&I!#Cj1!%IL$2S8^!#Cj-4!$b]18^!#Cj-!sD%S8_!sG1!#Cj+!sG'`!sG1!#Cj+!sG'a!sG1!#Cj+!sG'b!sG1!#Cj+!sG'c!sG1!#Cj+!sG'd!sG1!#Cj+!sG'e!#Cj%fO2S8gO2S8hO2S8iO2S8jO2S8k!#aJ~!#aJB4K!#aJ$l!#D$%m!#D$S8l!#D$V1Bf0!tK$S8n!#D2%o!#aJ/n!}rP_Q8k!}r~!}r-m!#D2S!v?V8o!#aJ/!v&Q`Q8j!v&~!v&4!#aJO!v&Y!#aJ,!v&QaQ8i!v&~!v&4!#aJO!v&Y!#aJ,!v&QbQ8h!v&~!v&4!#aJO!v&Y!#aJ,!v&QcQ8g!v&~!v&4!#aJO!v&Y!#aJ,!v&QdQ8f!v&~!v&4!#aJO!v&Y!#aJ,!v&Qe!#D2~!#D2/m!#D2S!v&Z!#aJ,n!#D2_M!#D2+ZQ6@Q6SQ4XQ4Y!s8$TQ4W!#D2&S!#D22V!#D2%p!#D2/V!#D21p!#D2/!sD$S8q!sG1!#D2,!sG&r!sG1!#D2,!sG&s!sG1!#D2,!sG&t!sG1!#D2,!sG&u!sG1!#D2,!sG&v!sG1!#D2,!sG&w!#D2%xO2S8yO2S8zO2S8{O2S8|O2S8}!#D2~!#D2CU!#D2$~!#D2$90!#D2T~!#D2\UO2S91!#D2$92!#D2-91!}rPqQ8}!vc~!vc,!v?%!#D2P!v?U92!#D2-!v&RrQ8|!v&~!v&4!#D2O!v&Y!#D2+!v&RsQ8{!v&~!v&4!#D2O!v&Y!#D2+!v&RtQ8z!v&~!v&4!#D2O!v&Y!#D2+!v&RuQ8y!v&~!v&4!#D2O!v&Y!#D2+!v&RvQ8x!v&~!v&4!#D2O!v&Y!#D2+!v&Rw!#D2~!#D2-!v&&!#D2O!v&Y!#D2+!v&N!#D26W!#D2+`Q6?Q7UQ4^Q4_f5!s<&gQ6>!s<$eQ4ff!sR'oQ6=Q6SQ4mQ4n!s8$kQ4l!#D^&j!#~V2!#D^%93!#~V/!#D^193!#~V/!#BH$94!sG1!#~V,!sG&5!sG1!#~V,!sG&6!sG1!#~V,!sG&7!sG1!#~V,!sG&8!sG1!#~V,!sG&9!sG1!#~V,!sG&:!#D^$9;O2S9<O2S9=O2S9>O2S9?O2S9@!#~V~!#~V4I!#DH%A!#DHS7I!#DHV7K!#D>%B!#~V/K!}~O94Q9@!}~~!}~-A!#D>S!v5V9B!#~V/!v&Q5Q9?!v&~!v&4!#~VO!v&Y!#~V,!v&Q6Q9>!v&~!v&4!#~VO!v&Y!#~V,!v&Q7Q9=!v&~!v&4!#~VO!v&Y!#~V,!v&Q8Q9<!v&~!v&4!#~VO!v&Y!#~V,!v&Q9Q9;!v&~!v&4!#~VO!v&Y!#~V,!v&Q:!#D>~!#D>/A!#D>S!v&Z!#~V,K!#D>_l!#D>+yQ6<Q6SQ4wQ4x!s8$sQ4v!#Cj&r!#aJ2u!#Cj%C!#aJ/u!#Cj1C!#aJ/!sD$S9D!sG1!#aJ,!sG&E!sG1!#aJ,!sG&F!sG1!#aJ,!sG&G!sG1!#aJ,!sG&H!sG1!#aJ,!sG&I!sG1!#aJ,!sG&J!#Cj%KO2S9LO2S9MO2S9NO2S9OO2S9P!#aJ~!#aJC!%jb$9Q!#D$%R!#D$S9Q!#D$V!#aJ$tO2S9S!#D2%T!#aJ/S!}rPDQ9P!}r~!}r-R!#D2S!v?V9T!#aJ/!v&QEQ9O!v&~!v&4!#D2N!v&Z!#aJ,!v&QFQ9N!v&~!v&4!#D2N!v&Z!#aJ,!v&QGQ9M!v&~!v&4!#D2N!v&Z!#aJ,!v&QHQ9L!v&~!v&4!#D2N!v&Z!#aJ,!v&QIQ9K!v&~!v&4!#D2N!v&Z!#aJ,!v&QJ!#D2~!#D2/R!#D2S!v&Z!#aJ,S!#D2_v!#D2'54Q6;Q6SQ52Q5!#DD$}Q51!#D2&|!#D21!&]}$2S9!&Oh/50!#D21!&Oh/!sD%S9V!sG1!#D2+!sG'W!sG1!#D2+!sG'X!sG1!#D2+!sG'Y!sG1!#D2+!sG'Z!sG1!#D2+!sG'[!sG1!#D2+!sG'!&Oh%9]O2S9^O2S9_O2S9`O2S9aO2S9b!#D2~!#D2C~!#D2$c!#D2%d!#D2Tc!#D2\~O2S9e!#D2%!&#V/9e!}rPVQ9!%|R~!%|R+!v?%!#D2P!v?U9!&#V/!v&RWQ9a!v&~!v&4!#D2O!v&Y!#D2,!v&QXQ9`!v&~!v&4!#D2O!v&Y!#D2,!v&QYQ9_!v&~!v&4!#D2O!v&Y!#D2,!v&QZQ9^!v&~!v&4!#D2O!v&Y!#D2,!v&Q[Q9]!v&~!v&4!#D2O!v&Y!#D2,!v&Q!&Ek~!&Ek/!v&&!#D2O!v&Y!#D2,e!#D2^51!#D2+>Q6:Q6SQ5<Q5=!s8$8Q5;!#D2%57!#D22:!#D2%!%~l/5:!#D21!%~l/!sD%S9h!sG1!#D2,!sG&i!sG1!#D2,!sG&j!sG1!#D2,!sG&k!sG1!#D2,!sG&l!sG1!#D2,!sG&m!sG1!#D2,!sG&!%~l%9oO2S9pO2S9qO2S9rO2S9sO2S9!%~l~!%~lC59!#D2$u!#D2%!%~lT9!%~l\59O2S9w!#D2%!%~l/9!%lTO9hQ9!%~l~!%~l+9!%~lT!v?V9!%~l/!v&RiQ9s!v&~!v&4!#D2O!v&Y!#D2,!v&QjQ9r!v&~!v&4!#D2O!v&Y!#D2,!v&QkQ9q!v&~!v&4!#D2O!v&Y!#D2,!v&QlQ9p!v&~!v&4!#D2O!v&Y!#D2,!v&QmQ9o!v&~!v&4!#D2O!v&Y!#D2,!v&Q!%~l~!%~l/9!%~lT!v&Z!#D2,!%~l_5;!#D2+HQ69Q6SQ5FQ5G!s8$BQ5E!#D2&!%Bf2!'=a$2S9!%~@/5D!#D21!%~@/!sD%S9z!sG1!#D2,!sG&{!sG1!#D2,!sG&|!sG1!#D2,!sG&}!sG1!#D2,!sG&~!sG1!#D2,!sG%:0!sG1!#D2,!sG&!%~@%:!s'$3O2S:4O2S:5O2S:6O2S:!%~@~!%~@C5CO2O3S:!%~@%:9!#D2S:8!#D2\CO2S:!%~@%:!%~@/:!%l$O9zQ:!%~@~!%~@+!v?%!#D2O!v?V:!%~@/!v&R{Q:6!v&~!v&4!#D2N!v&Z!#D2+!v&R|Q:5!v&~!v&4!#D2N!v&Z!#D2+!v&R}Q:4!v&~!v&4!#D2N!v&Z!#D2+!v&R~Q:3!v&~!v&4!#D2N!v&Z!#D2+!v&Q:0Q:2!v&~!v&4!#D2N!v&Z!#D2+!v&R!%~@~!%~@/!v&&!#D2N!v&Z!#D2+:!%~@_5E!#D2+RQ68Q6SQ5PQ5Q!s8$LQ5O!#D2&K!#D22N!#D2$:!%}R/5N!#D20:!%}R/!sD%S:=!sG1!#D2,!sG&>!sG1!#D2,!sG&?!sG1!#D2,!sG&@!sG1!#D2,!sG&A!sG1!#D2,!sG&B!sG1!#D2,!sG&!%}R%:DO2S:EO2S:FO2S:GO2S:HO2S:!%}R~!%}RC5M!#D2$J!#D2%!%}RT:!%}R\5MO2S:L!#D2%!%}R/:!%k:O:=Q:!%}R~!%}R+:!%}RT!v?V:!%}R/!v&R>Q:H!v&~!v&4!#D2O!v&Y!#D2,!v&Q?Q:G!v&~!v&4!#D2O!v&Y!#D2,!v&Q@Q:F!v&~!v&4!#D2O!v&Y!#D2,!v&QAQ:E!v&~!v&4!#D2O!v&Y!#D2,!v&QBQ:D!v&~!v&4!#D2O!v&Y!#D2,!v&Q!%}R~!%}R/:!%}RT!v&Z!#D2,!%}R_5O!#D2+YQ67Q7UQ5WQ5Xf3!s<&_Q66!s<$]Q5^f2!s<&fQ65!s<$dQ5ef1!s<&nQ64Q6SQ5lQ5m!s8$jQ5k!#Dt&i!$~82Z!#Dt%!%}h0Z!#Dt1!%}h0!sD$S:O!sG1!$~8,!sG&P!sG1!$~8,!sG&Q!sG1!$~8,!sG&R!sG1!$~8,!sG&S!sG1!$~8,!sG&T!sG1!$~8,!sG&!%}h%:VO2S:WO2S:XO2S:YO2S:ZO2S:!%}h~!%}h5!$a6%:!%}hU!$a6W7!$a+%:!%}h0!$NlO:OQ:!%}h~!%}h+:!%}hU!v5U:!%}h0!v&QPQ:Z!v&~!v&4!$~8O!v&Y!$~8,!v&QQQ:Y!v&~!v&4!$~8O!v&Y!$~8,!v&QRQ:X!v&~!v&4!$~8O!v&Y!$~8,!v&QSQ:W!v&~!v&4!$~8O!v&Y!$~8,!v&QTQ:V!v&~!v&4!$~8O!v&Y!$~8,!v&Q!%}h~!%}h/:!%}hU!v&Y!$~8,!$a+_5k!#DT+xQ63Q6SQ5vQ5w!s8$rQ5u!#Cj&q!#a`2t!#Cj%!%}h/5t!#Cj1!%}h/!sD%S:_!sG1!#a`,!sG&`!sG1!#a`,!sG&a!sG1!#a`,!sG&b!sG1!#a`,!sG&c!sG1!#a`,!sG&d!sG1!#a`,!sG&!%}h%:fO2S:gO2S:hO2S:iO2S:jO2S:!%}h~!%}hC5s!#a`$!%}h%:!%}hT:!%}h\5sO2S:!%}h%:!%}h/:!%kPO:_Q:!%}h~!%}h+:!%}hT!v?V:!%}h/!v&R`Q:j!v&~!v&4!#a`O!v&Y!#a`,!v&QaQ:i!v&~!v&4!#a`O!v&Y!#a`,!v&QbQ:h!v&~!v&4!#a`O!v&Y!#a`,!v&QcQ:g!v&~!v&4!#a`O!v&Y!#a`,!v&QdQ:f!v&~!v&4!#a`O!v&Y!#a`,!v&Q!%}h~!%}h/:!%}hT!v&Z!#a`,!%}h_5u!#D2'6!$&3$SQ5~Q60Q2^Q5|Q5!&}D&5{!#`v2P!#D2%!%}h/2P!#D21!%}h/!sD%S:q!sG1!#`v,!sG&r!sG1!#`v,!sG&s!sG1!#`v,!sG&t!sG1!#`v,!sG&u!sG1!#`v,!sG&v!sG1!#`v,!sG&!%}h%:xO2S:yO2S:zO2S:{O2S:|O2S:!%}h~!%}h47=!#Ct%~!#CtS7=!#CtV7?!#Cj$;0!#`v/?!}RPqQ:!%}H~!%}H+!v5%!#`vP!v5U;0!#`v/!v&QrQ:|!v&~!v&4!#`vO!v&Y!#`v,!v&QsQ:{!v&~!v&4!#`vO!v&Y!#`v,!v&QtQ:z!v&~!v&4!#`vO!v&Y!#`v,!v&QuQ:y!v&~!v&4!#`vO!v&Y!#`v,!v&QvQ:x!v&~!v&4!#`vO!v&Y!#`v,!v&Q!%}H~!%}H/!v&&!#`vO!v&Y!#`v,?!#Cj_!&|x%!sA5!s$Wg01Q8S;1Q2[!,J-$MQ1N!+dx$RGS;2O2S;3!,A\%;2Q1AQ26!,As$!s=0QQ20!s=521!s=81R!s=9W!sk92!s=94!s=83H!to9]!s=827!s=83_!to9!s=92:!s=9;!to9{!to9e!to9<!tX9h!s=84K!s=9U!sk9j!tA9C!to9m!t&9t!s=9~!s=859!s=9C!s=9M!u-9q!to9!tX92G!sk9y!tA9s!sT9F!s=&zQ;3O1!,J+2!s$WQ1MQ1!+vG&!s3'k!s/'r!s/'y!s/&32!s/'8!s/'?!s/'F!s/'P!s/'V!s/']!s/'g!s/'m!s/'t!s/'y!tP-44!s/':!s/'A!s/'I!s/'S!s/'!t+'4c!s/'j!s/'!u7'4|!s/&57!s/'!sw'5K!s/'!t}'5\!s/'b!s/'i!s/'q!s/'{Q1zQ1;!wL~!u;'2!tB'2x!s/&3!sJ'3!uD'3>!s/'E!s/'O!s/'U!s/'!uM'3f!s/'l!s/'s!s/'!wL0!tf'49!s/'@!s/'H!s/'R!s/'!t+'4!vS'4!vS'4!u7'4{!s/&56!s/'!sw'5J!s/'!t}'5[!s/'a!s/'h!s/'p!s/'z!wLoO6eQ!#9y'g01Rfg01T4S;4Q2\fJfKO3Q;4Q2]!s2%O6eO<pB0121fFfAfBO7i2;5C7164!s=$;i2<!s5$0!s5$<i2=4C!s4'=i2>4C128!s4$>i2?4C12!sB%?i2@4C10!sm%@i2A3C9!#=d$Ai2B3C8!sN%Bi2C3C7!s@%Ci2D3C72!s3$Di2E3C5!s@%Ei2F3C4!t8%Fi2G3C3!sM%Gi2H3C!tR&Hi2I3C2!tC%Ii2J3C1!sM%Ji2K2C!sL%Ki2L2EW!s2$L!s+$1i2M2S!+wd$Mi2N2S!tl%Ni2O2SC!s2$O!s+$2i2P1h!s1$Pi2Q1s!s1$Qi2R1p!s1$Ri2S1S!s1$Si2T2m'!s2$Ti2U1m!s1$Uo").
Qed.

(** zlib 1.4's inflateReset2 / hooked inflateReset: wrap (16), reqwrap (20), reqbits (64) and wbits (68) are stored
    too (reset2: the computed pair into both; the hooked reset: wrap := reqwrap, wbits := reqbits), then the pure
    reset. Wr covers [S + 8, S + 36) and [S + 48, S + 84) whole, so every scalar in them is a cell premise. *)
Lemma is6_set_rq : forall (m m' : mem) S p s h Wr wr rqw wb rqb,
  IS6P.is6_scalars m S p (iset_head s h) -> 0 <= S -> S + IS_SIZE <= 2^64 ->
  (forall x, S <= x < S + IS_SIZE -> outside Wr x -> m' (wa x) = m (wa x)) ->
  Wr = [(S + 8, S + 36); (S + 48, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168)] ->
  MemRel.cell psegs m' (S + 8) 4 HEAD -> MemRel.cell psegs m' (S + 12) 4 0 ->
  MemRel.cell psegs m' (S + 16) 4 wr -> MemRel.cell psegs m' (S + 20) 4 rqw ->
  MemRel.cell psegs m' (S + 24) 4 0 -> MemRel.cell psegs m' (S + 28) 4 (-1) -> MemRel.cell psegs m' (S + 32) 4 32768 ->
  MemRel.cell psegs m' (S + 48) 8 0 -> MemRel.cell psegs m' (S + 56) 8 0 ->
  MemRel.cell psegs m' (S + 64) 4 rqb -> MemRel.cell psegs m' (S + 68) 4 wb ->
  MemRel.cell psegs m' (S + 72) 4 0 -> MemRel.cell psegs m' (S + 76) 4 0 -> MemRel.cell psegs m' (S + 80) 4 0 ->
  MemRel.cell psegs m' (S + 96) 8 0 -> MemRel.cell psegs m' (S + 104) 4 0 ->
  MemRel.cell psegs m' (S + 120) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 128) 8 (ISLayout.codeptr_addr AddrP.d_inflate__fixedtables__lenfix AddrP.d_inflate__fixedtables__distfix S (CDyn 0)) ->
  MemRel.cell psegs m' (S + 160) 8 (S + 1384 + 4 * 0) ->
  MemRel.cell psegs m' (S + 7160) 4 1 -> MemRel.cell psegs m' (S + 7164) 4 (-1) ->
  IS6P.is6_scalars m' S p
    (iset_head (rk_updPr (rw_updPr (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap s wr) rqw) wb) rqb))) 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZiResetP ()) [] "#'`Ap%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1O1g002;Q10Q11Q15O1!sU%9pB1!t4$:Q1:g002]S1;g003;g004EQ!s3$5eS1<g006ES1=O1Q1;!s%+g007FS1>f:f8f7g008US1?f6f5O2O4g009oS1@g00:KS1Af9O2Q!s5%iS1Bf:g00;FS1CO2g00<Sg00=0S1D!uO$!uG&EQ1DQ18O1S1FO2S1GO2!tF%=NS1HQ1@f<f0!sf$=iS1If0Q1Bf<Q1CO2O2!s>$>ES1Jf9f1!s4$?JS1KQ19f?g00?dS1Lf2O1O1f@Q!s1'O3!v4%!s+%i201xpB1120Q1KQ1<Q1=O1f8g00@bS1Mg00ABS1N!v/%O2S1Og00AbS1P!vE'!t_$D!w=$S1QO2!s8,!x/&BBS1RQ!x'%SO1S1TO1S1UO1S1VO2O4Q1MQ1OQ!sx5!xx/R!vR+WO1S1XO1S1YO1S1ZO1S1[!tE3!sW$!s++!s`&\O1S1]O1S1^!s7%_O1S1`!tRCZ!sS%a!t28RQ!t_%bO1S1c!z8'd!uNIR!s%'!to&e!sf%!s3%f!t>5!sY%!w/$g!sK%h!s,%i!vfL!uu$jO1S1kO1S1l!sf%m!t:2_!s=%n!u=R!s%%c!u</o!s1,p!uG8!s%8eO1S1qO1S1rO1S1sO1S1t!s},!sv%u!}<&BgS1vQ1OO1S1wO3!s$/g00CGS1xg00DIS1yf>Q1Bf=Q1Q!|=$EPS1zQ!s%'g00E!t}-{g00FNO5Q1xQ1yf?Q1Bf>!u2$!z;$|O2Q1{Q1A!sH+@Q1Bf?!sH$6O1S1}!sH$f:!sG+AQ1Bf@!sG$!wH$~!sG3BQ1BfA!sG$YO1S20!t24CQ1BfB!sH$rO1S21!sH$g00GcS2!{P&!sR'DQ1BfC!sR$7O1S23!st&!wDA8O1S24!w21!s$$!s}'EQ1BfDQ!}&%!v\,Q1{!vZ+25!u&/FQ1Bf!#5@$sO1S26O2Q!sH1GQ1BfFQ1F!v/%>!s?+HQ1BfG!sa$hO1S27!sG%@!sG+IQ1BfH!uJ'UO1S2!u7$9!vX4JQ1BfI!ut-RQ1SO1S2:!u%%;O1S2<!s]4KQ1BfJ!s]$lO1S2=!sH4LQ1BfKQ!~~$!uM1MQ1BfL!w71b!vC,>!sq4NQ1BfMQ!~Y$25g00HAS2?!sg'R!wo1!s55T!t$'@!x'4!s=$A!spE!u}%B!sf9CfMg00INS2DQ1AO1O4!u0+OQ1BfNQ1DQ24O1S2E!v'%2?Q2AQ2CfNQ!sZ5PQ1BfOQ1m!vW&B!s6&D!ti4RQ!#7X$!t[/F!}x$JhS2!y6%!tE$HQ1AO2O2!t2+QQ1BfPQ!#4&$!{b%!|1/RQ1BfQ!y'1!~a,2I!s\%!|g+g00KE!#;k&!#5n5RQ!#;G&RQ!#:z;R!|I&!s0$`!sK=a!sK+d!sK=f!sK+i!sK=m!sK+n!sK=p!sK+u!sK%!#6I/!uk,;Q!#@#$Tf0O2Q!#?z&T!#?z'Q1Jf2f1O2Q!#?p$W!#?`'S2JfX!#?n9!#?i&>fUfTfSQ1?g00KcS2Kg00M3S2Lg01U@S2Mg01V]S2Ng01X8S2Og01YUS2PfRfOO2fNO2fMO2fLO!t4$!x~%4i212AG!t3$1i222WrpB0122!uE,S!uE0S!uE/!vN6T!xW+T!xW=T!xW+T!xW=T!xW+T!xW=T!xW+T!xW=T!xW+T!xW=T!xW+T!xW9!x$-V!wr+Q2J!wu7g00NCfUfT!t76S!v@$S2Q!s3&VO2S2R!tb8S!vF$S2S!s3&`O2S2T!sQ;aO2S2U!s3&dO2S2V!sQ;fO2S2W!s3&iO2S2X!sQ;mO2S2Y!s3&nO2S2Z!sQ;pO2S2[!s3&uO2S2\!vd4S2]fSfRQ1?fQfPO2S2^Q1?Q2KQ2LQ2MQ2NQ2OQ2PfQ!zo/fK!zs-S2_fJfIfHf0g00OVS2`g00P1S2a!zq$K!#JG$PKS2bfRO1Q!s,%O3S2cg00QRS2dQ2]!tv&!sw$eg00R]S2fQ25O1S2gO3S2hO2S2i!#5f%TQ2eQ25!sr'5S2jO2Q1HQ!tC1S=S2kQ2_O1S2lQ2kQ2^O1S2mO3Q!tC%2QQ2fQ1{O1S2nO3O2S2o!t1,QQ1{Q2lO5S2!vk$q!t05TUS2r!t0&sQ2r!t0&t!t0+!uM%|O2S2uQ!t2'v!t2,u!t2$sO5S2wO2S2x!t25UmS2y!t2&zQ2y!t2&{!t22}O2S2|!t2+}!t2,|!t2$zO5S2~O2S30!t25WES31!t2%32Q31!t2%33!t2120O2S34!t2'3!#:=&TQ34Q1{Q32O5S36O2S37!t25XaS38!t2&9Q38!t2&:!t221O2S3;!t2+<!t2,;!t2$9O5S3=O2S3>!t25Z:S3?!t2&@Q3?!t2&A!t22!t$$B!t2+C!t2,B!t2$@O5S3DO2S3E!t25[RS3F!t2&GQ3F!t2&HO3S3I!wY0DQ1kO1S3JO2S3KQ!{/$3LO2S3M!t@,KQ25Q3GO5S3NO2S3O!t@5\kS3P!t@&QQ3P!t@&R!{-,S!t'$O2S3S!xf,S!t$$QO5S3TO2S3U!t$5^DS3V!t$&WQ3V!t$&X!vN2!xA$Y!t2+Z!u4,Y!t2$WO5S3[O2S3\!t25_\S3]!t2&^Q3]!t2&_!t227O2S3`!wZ+a!t2,`!wZ$^O5S3bO2S3c!t25a5S3d!t2&eQ3d!t2&f!t229O2S3g!t2+h!t2,g!t2$eO5S3iO2S3j!t25bNS3!#3T%3lQ3!#3T%3m!t22<O2S3n!t2+!#3V+3n!t2$lO5S3pO2S3!#3V5cgS3!#3V%3sQ3!#3V%3!#3V12!{e$!#3V'3!#3V+3u!t2$sO5S3wO2S3!#3V5e@S3yfRO1Q!s,%O3S3z!zv3!#FX-\!#FN,3{O2S3|!{2&}O2S3~!tL,|!x|$!s|%5S40O2S41!tP5fIS42!u\%43Q42!u\%44!{6,U!z&'4!#3j+2UQ25Q43O5S46O2S4!#3j5gaS4!#3j%49Q4!#3j%4!#3j2>O2S4!#3j'4!#3j+4;Q1{Q49O5S4=O2S4!#3j5i9S4!#3j%4@Q4!#3j%4AO3S4B!u7'V!t'$S4CO2S4D!u:,V!t-$@O5S4EO2S4F!t-5jSS4G!t-&HQ4G!t-&IO3S4J!wn3tO1S4KO2S4L!t@&MO2S4N!uH,L!t@$HO5S4OO2S4P!t@5kmS4Q!t@&RQ4Q!t@&SO3S4T!y09RQ1q!y'+4UO2S4!ui'WO2S4X!tO,!ui%RO5S4YO2S4Z!tO2!#N<+Sg00mFS4[!tZ$O4S4\!sC-Q4[!tg$O4S4]!yA,W!yA+^!w,,W!yA$\O5S4_O2S4`!tB@naS4a!tB+b!tB0a!tB+c!y[2!x-$d!tL+e!uh,d!tL$bO5S4fO2S4g!w9410=S4h!w9&iQ4h!w9&jO3S4k!uQ'X!vp&lO2S4m!uT,X!vp$iO5S4nO2S4o!t-51XS4p!t-&qQ4p!t-&rO3S4s!xA<g!xA,tO2S4!#3i$S4vO2S4w!uW,u!tO$qO5S4xO2S4y!tO534S4z!tO&{Q4z!tO&|O3S4}!tO528!tE%~O2S50!tE%51O2S52!tE+50!tE${O5S53O2S54!tE54MS55!tE%56Q55!tE%57O3S58!tE22@O1S59O2S5:!t@&;O2S5!~m,5:Q1{Q56O5S5=O2S5!~m515eS5!~m&5@Q5!~m&5AO3S5B!t@3BO1S5CO2S5D!t@&EO2S5F!t@,D!t@$@O5S5GO2S5H!t@57>S5I!t@&JQ5I!t@&KO3S5L!xJ;!#\-$!w'$5MO2S5N!tO&OO2S5P!tO,N!tO$JO5S5QO2S5R!|I3!#XO$SQ2FO2S5SQ2GQ2Hg018VS5T!|T%2O2S5UQ1BQ!sF'Q5T!|W%!sA$V!}u,!#?<'5W!{G,YQ25Q5UO5S5XO2S5Y!u{59nS5Z!u{&[Q5Z!u{&\!t$,[!#8-&5]!t$,[!uT$[O5S5^O2S5_!t$5;FS5`!t$&aQ5`!t$&b!~]2IO2S5c!t2+d!v`,c!t2$aO5S5eO2S5f!t25<^S5g!t2&hQ5g!t2&iO3S5j!u7'\!wh&kO2S5l!u:,\!t-$hO5S5mO2S5n!t-5>5S5o!t-&pQ5o!t-&q!u:11!||$r!u:+s!u:,r!t2$pO5S5tO2S5u!t25?PS5v!t2&wQ5v!t2&x!t22!y<$y!t2+z!t2,y!t2$wO5S5{O2S5|g01@kS5}O2S5~O2S60O2S61O2S62O2S63O2S64O2S65O2S66O2S67O2S68O2S69O2S6:O2S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2g01AGS6OQ2iQ2jQ2`Q2cQ2hg01AaS6PQ1;!#QR&2!sC$aQ1@Q1BQ2eQ2gO2S6QQ2QO2Q1@Q2RQ2e!#Za$!w$%@Q6QQ2S!sD&T!sD&S6R!sG1U!sG&V!sG+S!sG1W!sG&X!sG+T!sG1Y!sG&Z!sG+U!sG1[!sG&\!sG+VQ!wd$6WO2S6XO2S6YO2S6Z!v0$B;Q1E!x_%6[Q1IQ1AQ1!vx$\!uu$A!#jX%!s?%GO2!#{>%6]!s/'^!sN'!s\$_Q5}g01Bc!s}%f1O3pB0000i232HapB0123S6`Q!sP$!sa'!s~+pB1!sF$af1Q6Pg01CGg01Cm!t/'O2Q6\eO1S6bQ6]Q1;Q1vg01DNS6cO1Q1<Q6cO1g01E:Q1;f!zE$dg01EXS6eQ1;!sB$F6S6fg01FZS6g!s;'GES6hg01GdS6iQ6ig01HDS6jg01HdS6kQ!sQ&Q6hQ!sG$Q!sB$IHS6l!|j%J3S6mQ1;Q!s+$g01JV!to$!{h$ng01K9S6o!s9$AO2O3S6pQ!s6&QO2S6qO3S6rg01K\S6s!sl%Q6nQ!s?%tO4g01LCS6uO7Q!t^9Q!tY$!s`-!t+%V!t<%vQ6sQ6pO4Q6uO7O7g01Lc!sm,jO2S6wg01MEf0f2!wE%N7S6xg01NWS6y!#`L$!s6$O7f0f!wT$yO3dg01Oc!uO%f1O3O4S6zi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!y7$7!}B$!}6'1Bf0!#\T$6{!vI&|!s;&!s3$}!{X%!s8%VO2S6~Q6{O2!yj$127f0fWO1i287__arith!t@$8i299__sat7166!s9$9i2:!s9+5!s9$:!s?%Q2`Q6RQ6ZQ6[Q6^Q6`Q6aQ!zB-Q!z=/Q6dQ!z+&Q6f!wo9!x-@rQ!xn0!x4%[!x4$70!x-&!xqQ`!sc%1!xq2Q6wQ6z!wi%!w]%!wT%!wL3!w7+[O2S72!w7/`O2S73!w76!w+%!v^%!vj4SQ6Y!vj~!vjCa!v,%4!vjXd!sc%5!vjcaO2S76!vj/dO2S77!vjSTQ6X!vj~!vjCf!v,%8!vjXi!sc%9!vjcfO2S7:!vj/iO2S7;!vjSUQ6W!vj~!vjCm!v,%<!vjXn!sc%=!vjcmO2S7>!vj/nO2S7?!vjSVQ5}!vj~!vjCp!v,%@!vjXu!sc%A!vjcpO2S7B!vj/uO2S7C!vjNg01PBS7DO4!s$,Q2heO4O3Q2`Q2qQ6Ng01P^S7EQ2oQ2pfE!sA&xQ6MQ7EQ2vQ2wfD!s<%30Q6L!s<$}Q2~fC!s<&7Q6KQ7EQ35Q36fA!s<&>Q6J!s<$<Q3=f@!s<&EQ6I!s<$CQ3Df?!s<&OQ6HQ6OQ3MQ3N!s8$IQ3LQ!#H%$3H!#G}1!#j{$2S7F!#G}-3K!#G}07F!#G}-!sD%S7G!sG1!#G}+!sG'H!sG1!#G}+!sG'I!sG1!#G}+!sG'J!sG1!#G}+!sG'K!#G}$7LO2S7MO2S7NO2S7OO2!{[~!{[-m!zv63J!zv%P!#Dc$7Q!z~$t!{iIvQ6sQ7P!{ST!#C%&3JO2S7!$,~$S7SQ!#Bw&6~Q7R!#3@N7GQ7O!vc~!vc,!v?%!#B2I!#At$!v?V7SQ!#Aj&73!v&SHQ7N!v&~!v&4!#AJH!#A4$!v&Z!#A&%77!v&SIQ7M!v&~!v&4!#@bH!#@L$!v&Z!#@B%7;!v&SJQ7L!v&~!v&4!#?zH!#?d$!v&Z!#?Z%7?!v&SK!#?P~!#?P-!v&&!#?:H!#>|$!v&Z!#>r%7C!v&O!#>c13L!#>c'3UQ6GQ7EQ3SQ3Tf>!s<&\Q6F!s<$ZQ3[f=!s<&cQ6E!s<$aQ3bf;!s<&jQ6D!s<$hQ3if:!s<&qQ6C!s<$oQ3pf9!s<&xQ6B!s<$vQ3wf8!s<%41Q6AQ6OQ3~Q40!sN$zQ3}!#>^&y!#_a5!#zS$2S7T!#>b/|!#>b1T!#>b/!sD$S7U!sG1!#>b,!sG&V!sG1!#>b,!sG&W!sG1!#>b,!sG&X!sG1!#>b,!sG&Y!#>b%ZO2S7[O2S7\O2S7]!#>b~!#>bC{!#>b$^!#>b%_!#>bT^!#>b\{O2S7`!#>b%a!#>b/`!~RPUQ7]!~R~!~R-_!#>bT!v?U7a!#>b/!v&QVQ7\!v&~!v&4!#>bO!v&Y!#>b,!v&QWQ7[!v&~!v&4!#>bO!v&Y!#>b,!v&QXQ7Z!v&~!v&4!#>bO!v&Y!#>b,!v&QY!#>b~!#>b/_!#>bT!v&Y!#>b,`!#>b[}!#>b'47Q6@Q7EQ45Q46f7!s<&>Q6?!s<$<Q4=f6!s<&FQ6>Q6OQ4DQ4E!s8$BQ4C!#=b%4A!#vA2VQ2nO2S7b!#vA/V!#=^1b!#vA/!sD$S7c!sG1!#vA,!sG&d!sG1!#vA,!sG&e!sG1!#vA,!sG&f!sG1!#vA,!sG&g!#=^%hO2S7iO2S7jO2S7k!#=^~!#=^375!#=X%2HO2S7lO3S7m!#=ST5!#=SV77!tD&n!#=I/7!}9PcQ7k!}9~!}9-m!#=IT!v5U7n!#=I/!v&QdQ7j!v&~!v&4!#=IO!v&Y!#=I,!v&QeQ7i!v&~!v&4!#=IO!v&Y!#=I,!v&QfQ7h!v&~!v&4!#=IO!v&Y!#=I,!v&Qg!#=I~!#=I/m!#=IT!v&Y!#=I,7!#=IZ4C!#=I+PQ6=Q6OQ4NQ4O!s8$JQ4M!#<u&I!#<u1!$JN$2S7o!#<u-4L!#<u1o!#<u-!sD%S7p!sG1!#<u+!sG'q!sG1!#<u+!sG'r!sG1!#<u+!sG's!sG1!#<u+!sG't!#<u%uO2S7vO2S7wO2S7x!#SU~!#SUB4K!#SU$yQ!#=$$z!#=$Ty!#=$V1Bf0!tK$S7{!#=2%|!#=2/!#wSO7pQ7x!|z~!|z-z!#=2T!v?U7|!#=2/!v&QqQ7w!v&~!v&4!#=2O!v&Y!#=2,!v&QrQ7v!v&~!v&4!#=2O!v&Y!#=2,!v&QsQ7u!v&~!v&4!#=2O!v&Y!#=2,!v&Qt!#=2~!#=2/z!#=2T!v&Y!#=2,{!#=2[M!#=2+ZQ6<Q6OQ4XQ4Y!s8$TQ4W!#=2&S!#=22!#S%&}!#=2/!#S%2}!#=2/!#QU%~!sG1!#=2,!sG%80!sG1!#=2,!sG&1!sG1!#=2,!sG&!tR2!#=2,!sG&3!#=2$84O2S85O2S86O2S87!#=2~!#=2CUO2O3S88!#=2$89!#=2S88!#=2\UO2S8:!#=2$8;!#=2-8:!|zP~Q87!vc~!vc,!v?%!#=2O!v?V8;!#=2-!v&Q80Q86!v&~!v&4!#=2N!v&Z!#=2+!v&R1Q85!v&~!v&4!#=2N!v&Z!#=2+!v&R2Q84!v&~!v&4!#=2N!v&Z!#=2+!v&R3!#=2~!#=2-!v&&!#=2N!v&Z!#=2+!v&N!#=22W!#=2+`Q6;Q7EQ4^Q4_f5!s<&gQ6:!s<$eQ4ff!sR'oQ69Q6OQ4mQ4n!s8$kQ4l!#=^&j!#ia2X!#=^$8<!#ia/X!#=^08<!#ia/!sD$S8=!sG1!#ia,!sG&>!sG1!#ia,!sG&?!sG1!#ia,!sG&@!sG1!#ia,!sG&A!#=^%BO2S8CO2S8DO2S8E!#ia~!#ia49!#=H%F!#=HS79!#=HV7!#jt%8G!#SJ/;!}-P=Q8E!}-~!}--F!#=>S!v5V8G!#SJ/!v&Q>Q8D!v&~!v&4!#SJO!v&Y!#SJ,!v&Q?Q8C!v&~!v&4!#SJO!v&Y!#SJ,!v&Q@Q8B!v&~!v&4!#SJO!v&Y!#SJ,!v&QA!#=>~!#=>/F!#=>S!v&Z!#SJ,;!#=>[l!#=>+yQ68Q6OQ4wQ4x!s8$sQ4v!#<j&r!#SJ2u!#<j%H!#SJ/u!#<j1H!#SJ/!sD$S8I!sG1!#SJ,!sG&J!sG1!#SJ,!sG&K!sG1!#SJ,!sG&L!sG1!#SJ,!sG&M!#<j%NO2S8OO2S8PO2S8Q!#SJ~!#SJCt!#SJ$R!#=$%S!#=$S8R!#=$V!#SJ$tO2S8T!#=2%U!#SJ/T!|zPIQ8Q!|z~!|z-S!#=2S!v?V8U!#SJ/!v&QJQ8P!v&~!v&4!#SJO!v&Y!#SJ,!v&QKQ8O!v&~!v&4!#SJO!v&Y!#SJ,!v&QLQ8N!v&~!v&4!#SJO!v&Y!#SJ,!v&QM!#=2~!#=2/S!#=2S!v&Z!#SJ,T!#=2[v!#=2'54Q67Q6OQ52Q5!#=D$}Q51!#=2&|!#=21!%C#$2S8V!#=2-50!#=21V!#=2-!sD%S8W!sG1!#=2+!sG'X!sG1!#=2+!sG'Y!sG1!#=2+!sG'Z!sG1!#=2+!sG'[!#=2%\O2S8]O2S8^O2S8_!#=2~!#=2C~!#=2$`!#=2%a!#=2T`!#=2\~O2S8b!#=2%c!#=2/b!|zPWQ8_!|z~!|z-a!#=2T!v?U8c!#=2/!v&QXQ8^!v&~!v&4!#=2O!v&Y!#=2,!v&QYQ8]!v&~!v&4!#=2O!v&Y!#=2,!v&QZQ8\!v&~!v&4!#=2O!v&Y!#=2,!v&Q[!#=2~!#=2/a!#=2T!v&Y!#=2,b!#=2Z51!#=2+>Q66Q6OQ5<Q5=!s8$8Q5;!#=2%57!#=22:!#=2%d!#=2/:!#=21d!#=2/!sD$S8e!sG1!#=2,!sG&f!sG1!#=2,!sG&g!sG1!#=2,!sG&h!sG1!#=2,!sG&i!#=2%jO2S8kO2S8lO2S8m!#=2~!#=2B59!#=2$n!#=2%o!#=2Tn!#=2[59O2S8p!#=2%q!#=2/p!|zPeQ8m!|z~!|z-o!#=2T!v?U8q!#=2/!v&QfQ8l!v&~!v&4!#=2O!v&Y!#=2,!v&QgQ8k!v&~!v&4!#=2O!v&Y!#=2,!v&QhQ8j!v&~!v&4!#=2O!v&Y!#=2,!v&Qi!#=2~!#=2/o!#=2T!v&Y!#=2,p!#=2[;!#=2+HQ65Q6OQ5FQ5G!s8$BQ5E!#=2&!$iq2!%lc$2S8r!#=2/D!#=21r!#=2/!sD$S8s!sG1!#=2,!sG&t!sG1!#=2,!sG&u!sG1!#=2,!sG&v!sG1!#=2,!sG&w!#=2%xO2S8yO2S8zO2S8{!#=2~!#=2CC!#=2$|!#=2%}!#=2T|!#=2\CO2S8~!#=2$90!#=2/~!|zPsQ8{!|z~!|z-}!#=2T!v?U90!#=2/!v&QtQ8z!v&~!v&4!#=2O!v&Y!#=2,!v&QuQ8y!v&~!v&4!#=2O!v&Y!#=2,!v&QvQ8x!v&~!v&4!#=2O!v&Y!#=2,!v&Qw!#=2~!#=2/}!#=2T!v&Y!#=2,~!#=2[E!#=2+RQ64Q6OQ5PQ5Q!s8$LQ5O!#=2&K!#=22N!#=2$91!#=2/N!#=2091!#=2/!sD$S9!sG2!#=2,!sG&3!sG1!#=2,!sG&4!sG1!#=2,!sG&5!sG1!#=2,!sG&6!#=2$97O2S98O2S99O2S9:!#=2~!#=2CMO2O3S9;!#=2$9<!#=2S9;!#=2\MO2S9=!#=2%>!#=2-9=!|zO92Q9:!vc~!vc,!v?%!#=2O!v?V9>!#=2-!v&R3Q99!v&~!v&4!#=2N!v&Z!#=2+!v&R4Q98!v&~!v&4!#=2N!v&Z!#=2+!v&R5Q97!v&~!v&4!#=2N!v&Z!#=2+!v&R6!#=2~!#=2-!v&&!#=2N!v&Z!#=2+!v&N!#=22O!#=2+YQ63Q7EQ5WQ5Xf3!s<&_Q62!s<$]Q5^f2!s<&fQ61!s<$dQ5ef1!s<&nQ60Q6OQ5lQ5m!s8$jQ5k!#=t&i!$T82\!#=t%?!$T8/\!#=t1?!$T8/!sD$S9@!sG1!$T8,!sG&A!sG1!$T8,!sG&B!sG1!$T8,!sG&C!sG1!$T8,!sG&D!#=t%EO2S9FO2S9GO2S9H!$T8~!$T84A!#=^%I!#=^S7A!#=^V7C!#=T%J!$T8/C!}DP@Q9H!}D~!}D-I!#=TS!v5V9J!$T8/!v&QAQ9G!v&~!v&4!$T8O!v&Y!$T8,!v&QBQ9F!v&~!v&4!$T8O!v&Y!$T8,!v&QCQ9E!v&~!v&4!$T8O!v&Y!$T8,!v&QD!#=T~!#=T/I!#=TS!v&Z!$T8,C!#=T[k!#=T+uQ5~Q7EQ5sQ5tfB!s<&|Q5}!s<$zQ5{f<O3!si2!s$[g01Q8S9KQ2]!'%j$MQ1N!&FT$RGS9LO2S9M!&z\%9LQ1AQ25!&zs$!s=0QQ1{!s=6|!s=9}!s=820!s=91!s=93!s=83J!to9[!s=826!s=97!tA99!s=9<!s=9=!to9{!to9a!tX9>!v`9d!s=84K!s=9U!sk9f!tA9E!to9i!t&9t!s=9~!s=85!v`95C!s=9M!u-9m!to9p!wM9I!sk9u!s=9!u-91F!s=&vQ9MO1!''+-!s$[Q1MQ1!&W/&!s3'm!s/'t!s/'{!s/&3!sW'3:!s/'A!s/'H!s/'R!s/'X!s/'_!s/'f!s/'!t1'3!t1'!&su%!s3%44!s/'!t5'4!t5'4I!s/'S!s/']!s/'c!s/'j!s/'r!s/'|!s/&57!s/'!sw'5K!s/'V!s/'\!s/'b!s/'i!s/'q!s/'xQ1vQ1;!wL~l!s/'s!s/'z!s/&32!s/'9!s/'@!s/'G!s/'Q!s/'W!s/'^!s/'e!s/'!t1'3!t1'!wL1!tf'4!t5'4!t5'4!x['4!x['4!vS'4!vS'4!vS'4!vS'4!y]'56!s/'!sw'5J!s/'U!s/'[!s/'a!s/'h!s/'p!s/'w!wLoO6eQ!#9y'g01Rfg01T4S9NQ2^fRfSO3Q9NQ2_!s2%O6eO<pB0121fNfEfFO7i2;5C7164!s=$;i2<!s5$0!s5$<i2=4C!s4'=i2>4C128!s4$>i2?4C12!sB%?i2@4C10!sm%@i2A3C9!#>4$Ai2B3C8!sN%Bi2C3C7!s@%Ci2D3C72!s3$Di2E3C6!t'%Ei2F3C!tc&Fi2G3C5!sZ%Gi2H3C4!sM%Hi2I3C3!sg%Ii2J3C!tl&Ji2K3C2!sg%Ki2L3C!tx&Li2M3C1!st%Mi2N3C1!sg%Ni2O2C!sf%Oi2P2EW!s2$P!s+$1i2Q2S!&Yt$Qi2R2S!sv%Ri2S2SC!s2$Si2T3rqb!s3$Ti2U2w!s2%Ui2V3rqw!s3$Vi2W2w!'@R$!t0%2i2X1h!s1$Xi2Y1s!s1$Yi2Z1p!s1$Zi2[1S!s1$[i2\2m'!s2$\i2]1m!s1$]o").
Qed.

Section ResetP.
  Context {rc : runConstT}.

  (*                      (      G10, FORCED,             /    ): r2 does not link inflateResetKeep, and       's Tr2/Sp
     ZiStmtDP (the one r2 copy,    ) has no inflateResetKeep_stmtP. So r2a's theorem resetkeep_P (l.427-646) is dropped.
     No other text uses it. The lemmas above (rk_updPr, is6_set_rkPr, r_modelPr ...) are unchanged: inflateReset and
     inflateReset2 still reach the model's inflateResetKeep inside zlib. *)


End ResetP.

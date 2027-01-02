(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_iinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 188 of its 230 lines of code are new or changed and 792 lines of the source are left out. *)
(** * GzU.UIReset — inflateReset's call contract at the light inflate representation on gzio's UBSan 1.4 image


    1.4's gz_look calls inflateReset on a 'G' handle (direct -1, junk -1), so G-Look's gz_look_ok takes
    [UPLook.ireset_spec_u] (the U twin of GzReadCallsG.ireset_spec) as its Section hypothesis IRESET; this file states
    that contract at the U instance's light relation ([zriU] = GzI/IInstance's [zriG] at [usegs] and the UBSan link's
    zcalloc / zcfree, as GzU/UIBridge) with the light model's reset ([GRESET]: the handle is unchanged).
    UBSan inflateReset at 0x19b3c: frame 32; inflateStateCheck (zalloc / zfree non-NULL, the state non-NULL and
    8-aligned (UBSan trap), state->strm = strm, mode in [HEAD, SYNC]); when wbits (64) differs from the requested
    bits (68) and a window is allocated, zfree through strm->zfree (0x19bd4) — never at the light relation, whose
    state is inflateReset2(31)'s post ([GiEnd.gi_repG]: wbits 15 at both, window NULL); then inflateResetKeep's
    stores and wsize / whave / wnext = 0, Z_OK.  The Section is GzU/UIBridge's (laws, FREE for the zfree branch)
    with the reset's stack budget and the model's reset. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require InitMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UReadCalls UGiKit UGiReset2 UPLook UGiEnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Local Notation zriU addr := (zriG usegs Z_ZCALLOC Z_ZCFREE addr).

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition ur_post (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte) (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas : word) (padT : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' S (gi_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
                                                            CB 8 (GiReset2.gi_dt14 jdt); C8 (wz 0); CB 8 jrs])
    /\ rw_cells usegs m' As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)
    /\ rw_cells usegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT].

Lemma ur_walk : forall (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt jrs : list byte)
    (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas : word) (padT : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x3fae0 <= lo ->
  rw_cells usegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 8 jdt; C8 (wz 0); CB 8 jrs]) ->
  rw_cells usegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  rw_cells usegs m (As + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 7176 <= lo -> (S + 112 <= As \/ As + 7176 <= S) ->
  S mod 8 = 0 -> As mod 8 = 0 ->
  mem_inv usegs m ->
  evt usegs (ur_post S As lo ni ai no ao p1 p2 jdt jrs v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas padT ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZC_INFLATERESET_U) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT SPS S63 LO63 As0 As1 SA S8 A8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gi_pub in ZS. cbn [app] in ZS.
  apply (rw_cells_split_CB usegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to);
                                      C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)]
           8 jdt [C8 (wz 0); CB 8 jrs] [4; 4]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  apply ireset_post31_split in GA. unfold GiEnd.ireset_post31s in GA.
  unfold GZC_INFLATERESET_U. carve_frame 32%nat STK.
  do 8 zs. br_false. do 2 zs. br_false.
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 6 zs. br_false.
  do 3 zs. br_true.
  do 6 zs. br_false.
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 4 zs. br_false.
  do 10 zs. br_false.
  do 2 zs.
  do 12 zs.
  apply (rw_cells_merge usegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA. cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA.
  do 6 zs.
  do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. unfold ur_post. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [| split; [exact GA| exact GT]].
  unfold gi_pub, Z_ZCALLOC, Z_ZCFREE, GiReset2.gi_dt14; cbn [app].
  eapply gi_cells_recast; [exact ZS| |].
  - pose proof ZS as Z'. destruct Z' as [[W _] _]. cbn [cells_wf cell_wf] in W |- *.
    repeat match type of W with _ /\ _ => let A := fresh "Wa" in destruct W as [A W] end.
    repeat split; try exact I; try assumption.
    rewrite length_app, length_le4. lia.
  - cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma ur_rw_cells_app : forall m A cs1 cs2,
  rw_cells usegs m A (cs1 ++ cs2) <->
  rw_cells usegs m A cs1 /\ rw_cells usegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption| split; [exact B1| rewrite L1; exact B2]] |].
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

Lemma ur_outside_app : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[a b] W1 IH]; intros W2 x H; cbn [app outside] in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [H3 H4]. split; [split; assumption| exact H4].
Qed.

Section IReset.
Context {St ptr DS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS ptr.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable reset_stack : Z.
(** the gz layer's free (inflateReset's zfree branch) *)
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
(** the env laws, as GzU/UIBridge *)
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 0x3fae0.
Hypothesis L_lo : law_lo_img env 0x3fae0.
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
(** the light model's reset keeps the handle, and the reset's stack budget (frame 32; zfree's free below it) *)
Hypothesis GRESET : forall i, gi_reset gops i = i.
Hypothesis STK_RESET : 32 <= reset_stack /\ 32 + cstack_of CFree <= reset_stack.

Lemma ur_owned_bounds : forall c s m O sp tp lo a b, env c s m O sp tp lo -> owned_in addr O [(a, b)] -> b <= lo.
Proof.
  intros c s m O sp tp lo a b E OW. pose proof (L_heap _ _ _ _ _ _ _ E) as HB.
  rewrite Forall_forall in HB. unfold owned_in in OW. apply Forall_cons_iff in OW.
  destruct OW as [(lo' & hi' & Hin & H1 & H2) _]. cbn [fst snd] in H1, H2.
  specialize (HB _ Hin). cbn [fst snd] in HB. lia.
Qed.

Lemma ur_outside_owned : forall O W x, owned_in addr O W -> outside (fp_of addr O) x -> outside W x.
Proof.
  intros O W. induction W as [|[a b] W IH]; intros x OW Ho; [exact I|].
  apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) OW]. cbn [fst snd] in H1, H2.
  split; [| exact (IH x OW Ho)].
  pose proof (GzCall.outside_mem _ _ _ x Hin Ho). lia.
Qed.

Lemma ur_kx_stack : forall c s m O sp tp lo Kx, env c s m O sp tp lo -> kx_off addr O sp Kx ->
  disj_all [(lo, bv_unsigned sp)] Kx.
Proof.
  intros c s m O sp tp lo Kx E HK. pose proof (L_sep _ _ _ _ _ _ _ E) as SEP. rewrite Forall_forall in SEP.
  unfold disj_all. unfold kx_off in HK. refine (Forall_impl _ _ HK). intros [a b] [OW|H]; cbn [fst snd disjoint_from] in *.
  - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
    cbn [fst snd] in H1, H2. specialize (SEP _ Hin). cbn [fst snd] in SEP. split; [lia| exact I].
  - split; [lia| exact I].
Qed.

(** The contract, given the stream's alignment (UBSan's check at 0x19b5c traps on an unaligned strm) and the
    stream apart from the state block. *)
Lemma ireset_core : forall (O : list (ptr * Z)) (S ni ai no ao : Z) (i : ptr) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx ->
  owned_in addr (O ++ iblocks i) [(S, S + ZSTREAM_SIZE)] -> 0 < S ->
  S mod 8 = 0 -> (S + 112 <= addr i \/ addr i + 7176 <= S) -> 0 < addr i ->
  call_contract usegs env frame GZC_INFLATERESET_U reset_stack (O ++ iblocks i) (gret gops (gi_reset gops i)) [] Kx (fun _ => O ++ iblocks i)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells usegs m S (zs_head ni ai (i_tin i) no ao (i_tout i) p1 p2) /\ zriU addr m S i /\ a0 = wz S
       /\ kx_off addr (O ++ iblocks i) sp Kx)
    (fun i' _ m' a0' =>
       a0' = gzw Z_OK /\ iblocks i' = iblocks i
       /\ (exists p1' p2', rw_cells usegs m' S (zs_head ni ai (i_tin i') no ao (i_tout i') p1' p2'))
       /\ zriU addr m' S i').
Proof.
  intros O S ni ai no ao i p1 p2 Kx DJ OWS S0 S8 SEPI IPOS.
  unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZH & ZR & -> & KO) LOSP SP16 FRM.
  rewrite GRESET. rewrite gret_mret. apply implM_ret.
  destruct STK_RESET as [SE1 SE2].
  unfold ZSTREAM_SIZE in *. unfold i_tin, i_tout in *.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB. pose proof (L_lo _ _ _ _ _ _ _ ENV) as LOI.
  pose proof (ur_owned_bounds _ _ _ _ _ _ _ _ _ ENV OWS) as SLO.
  pose proof (L_heap _ _ _ _ _ _ _ ENV) as HB.
  unfold fp_of in HB. rewrite map_app in HB. apply Forall_app in HB. destruct HB as [_ HB].
  cbn [iblocks map fst snd] in HB. apply Forall_cons_iff in HB. destruct HB as [HBi _].
  cbn [fst snd] in HBi. unfold GI_STATE_SIZE in HBi.
  pose proof (Halign _ _ _ _ _ _ _ ENV) as AL.
  unfold fp_of in AL. rewrite map_app in AL. apply Forall_app in AL. destruct AL as [_ AL].
  cbn [iblocks map fst snd] in AL. apply Forall_cons_iff in AL. destruct AL as [ALi _]. cbn [fst] in ALi.
  assert (A8 : addr i mod 8 = 0) by lia.
  unfold zriG, GiEnd.gi_repG, GiEnd.gi_stateG in ZR.
  destruct ZR as ((v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & GA & GT) & (jdt & jrs & ZQ)).
  assert (ZS : rw_cells usegs m S (gi_pub ni ai 0 no ao 0 p1 p2 ++ GiEnd.gi_privG Z_ZCALLOC Z_ZCFREE (addr i) jdt jrs)).
  { apply ur_rw_cells_app. split; [exact ZH|].
    replace (S + Z.of_nat (cells_size (gi_pub ni ai 0 no ao 0 p1 p2))) with (S + 48) by reflexivity. exact ZQ. }
  unfold GiEnd.gi_privG in ZS.
  eapply evt_mono; [exact (ur_walk S (addr i) lo ni ai 0 no ao 0 p1 p2 jdt jrs v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas padT
                             ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                             STK ltac:(lia) LOI ZS GA GT S0 SLO ltac:(lia) IPOS ltac:(lia) SEPI S8 A8 MI)|].
  intros ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & -> & MU' & WM' & MI' & STK' & ZS' & GA' & GT').
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (O ++ iblocks i)) m m').
  { eapply munch_weaken; [| exact MU']. intros x [H1 H2].
    pose proof (ur_outside_owned (O ++ iblocks i) _ x OWS H2) as [HS _].
    unfold fp_of in H2. rewrite map_app in H2. apply ur_outside_app in H2. destruct H2 as [_ H2].
    cbn [iblocks map fst snd outside] in H2. unfold GI_STATE_SIZE in H2.
    cbn [outside]. repeat split; lia. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MUo WM' MI') as [ENV' FRo].
  assert (DJs : disj_all [(lo, bv_unsigned sp)] Kx) by exact (ur_kx_stack _ _ _ _ _ _ _ Kx ENV KO).
  assert (DJ4 : disj_all [(lo, bv_unsigned sp); (S, S + 112); (addr i, addr i + 168); (addr i + 7160, addr i + 7168)] Kx).
  { unfold disj_all in DJ, DJs |- *. rewrite Forall_forall in DJ, DJs |- *. intros iv Hiv.
    specialize (DJ _ Hiv). specialize (DJs _ Hiv). cbn [fp_of iblocks map fst snd disjoint_from] in DJ, DJs |- *.
    unfold GI_STATE_SIZE in DJ. destruct DJ as (D1 & D2 & _). destruct DJs as (D0 & _).
    repeat split; try exact I; lia. }
  apply ur_rw_cells_app in ZS'. destruct ZS' as [ZH' ZQ'].
  replace (S + Z.of_nat (cells_size (gi_pub ni ai 0 no ao 0 p1 p2))) with (S + 48) in ZQ' by reflexivity.
  unfold gz_post. exists w0, w1, w2, (wz 0), c1, c2, c3, c4, c5, c6, c7, w3, w4, w5, w6, F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|]. split; [exact ENV'|]. split; [exact FRo|].
  split; [exact (GzCall.disj_all_keeps usegs _ Kx m m' MU' WM' DJ4)|].
  cbv beta. split; [apply bv_eq; vm_compute; reflexivity|]. split; [reflexivity|].
  split; [exists p1, p2; exact ZH'|].
  unfold zriG, GiEnd.gi_repG, GiEnd.gi_stateG. split.
  - exists v32, v92, v96, v100, v120, v124, v128, v132, v136, v140, vwas, padT. split; [exact GA'| exact GT'].
  - exists (GiReset2.gi_dt14 jdt), jrs. exact ZQ'.
Qed.

Theorem ireset_spec_ok : ireset_spec_u gops reset_stack addr (zriU addr) i_tin i_tout iblocks env frame.
Proof using gret_mret Halign FREE L_mi L_stk L_sep L_perm L_own L_push L_pop L_trans L_mono L_above L_heap L_img L_lo
  L_sp L_relro GRESET STK_RESET.
  unfold ireset_spec_u. intros O S ni ai no ao i p1 p2 Kx DJ OWS S0 S8 SEP POS.
  unfold fp_of in SEP, POS. cbn [iblocks map fst snd] in SEP, POS.
  apply Forall_cons_iff in SEP. destruct SEP as [SEP _]. apply Forall_cons_iff in POS. destruct POS as [POS _].
  cbn [fst snd] in SEP, POS. unfold GI_STATE_SIZE, ZSTREAM_SIZE in SEP.
  apply (ireset_core O S ni ai no ao i p1 p2 Kx DJ OWS S0 S8); lia.
Qed.

End IReset.

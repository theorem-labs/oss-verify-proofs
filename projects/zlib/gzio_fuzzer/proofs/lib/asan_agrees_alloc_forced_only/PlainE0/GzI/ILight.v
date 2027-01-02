(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_iinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 205 of its 252 lines of code are new or changed and 776 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/ubsan_agrees_alloc_forced_only/PlainE0/GzI/ILight.v of this fuzz target, with its module paths changed. *)
(** * PlainE0.GzI.ILight — the light inflate stream relation of the equivalence rows at zlib 1.4, and its contracts
      on gzio's plain image

    [zriL addr m S i]: GzI/IInstance's light relation [zri] (the stream at [S] holds the state block at [addr i]
    as inflateInit2(strm, 31) leaves it), AND the stream lies apart from the state block, AND the block's address
    is positive.  zlib 1.4's gz_look calls inflateReset, whose walk writes the stream and the state block and asks
    the two apart and the block's address positive.  The plain 1.4 gz_look takes inflateReset's
    contract in GzReadCallsG.ireset_spec's form, which has no such premises: the full relation of the plain halts
    row (GzI/IInstRSi) carries them inside, and the UBSan twin takes them as premises of its own ireset_spec_u.
    So at the light instance the relation carries them.
    - [zriL_keep] / [zriL_frame]: IInstance's two laws (the added conjuncts read no memory);
    - [iinit2_spec_L]: inflateInit2's contract at [zriL] from the contract at [zri] (PlainE0/GzI/IBridge): the fresh
      block misses every owned block and the stream is owned, and the fresh block's address is positive;
    - [iend_spec_L]: inflateEnd's contract at [zriL] from the contract at [zri] (a stronger precondition);
    - [lr_walk] / [ireset_spec_L]: inflateReset at the light relation.  The plain twin of projects/zlib/gzio_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/GzU/UIReset.v: the walk is GzI/GiReset2.ireset14_spec's step script (the same function, at
      0x20b80) from the state inflateInit2 left ([ireset_post31], the mode / last cell cut by
      GiEnd.ireset_post31_split) instead of the state inside inflateInit2; the contract is [ireset_core] of projects/zlib/gzio_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/GzU/UIReset.v
      at psegs, without UBSan's two alignment premises, with the separation and the positive address read off
      [zriL].  The light model's reset keeps the handle ([GRESET]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiKit GiReset2 GiEnd IInstance.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Local Notation mem := (word -> option byte).

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Rel.
Context {ptr : Type}.
Variable addr : ptr -> Z.

Definition zriL (m : mem) (S : Z) (i : ptr) : Prop :=
  zri addr m S i /\ (S + ZSTREAM_SIZE <= addr i \/ addr i + GI_STATE_SIZE <= S) /\ 0 < addr i.

Lemma zriL_keep : forall m m' S i, zriL m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zriL m' S i.
Proof. intros m m' S i [H R] K. split; [exact (zri_keep addr m m' S i H K) | exact R]. Qed.

Lemma zriL_frame : forall W m m' S i, zriL m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zriL m' S i.
Proof.
  intros W m m' S i [H R] MU WM D1 D2.
  split; [exact (zri_frame addr W m m' S i H MU WM D1 D2) | exact R].
Qed.

End Rel.

(* ------------------------------------------------------------------------- *)
(* inflateReset's walk from the state inflateInit2 left                       *)
(* ------------------------------------------------------------------------- *)

Definition lr_post (S As lo : Z) (ni ai no ao : Z) (p1 p2 jdt jrs : list byte)
    (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas : word) (padT : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m m' /\ wmono psegs m m'
    /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' S (gi_pub ni ai 0 no ao 0 p1 p2
                            ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
                                CB 8 (gi_dt14 jdt); C8 (wz 0); CB 8 jrs])
    /\ rw_cells psegs m' As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)
    /\ rw_cells psegs m' (As + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT].

Lemma lr_walk : forall (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt jrs : list byte)
    (v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas : word) (padT : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x40000 <= lo ->
  rw_cells psegs m S (gi_pub ni ai ti no ao to p1 p2
                      ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 8 jdt; C8 (wz 0);
                          CB 8 jrs]) ->
  rw_cells psegs m As (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140) ->
  rw_cells psegs m (As + 7160) [C8 (wz 18446744069414584321); C4 vwas; CB 4 padT] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 7176 <= lo -> (S + 112 <= As \/ As + 7176 <= S) ->
  mem_inv psegs m ->
  evt psegs (lr_post S As lo ni ai no ao p1 p2 jdt jrs v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas padT
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_IRESET14) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT SPS S63 LO63 As0 As1 SA MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold gi_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  apply (rw_cells_split_CB psegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to);
                                      C8 (wz 0); C8 (wz As); C8 (wz 117548); C8 (wz 117564); C8 (wz 0)]
           8 jdt [C8 (wz 0); CB 8 jrs] [4; 4]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  apply ireset_post31_split in GA. unfold ireset_post31s in GA.
  unfold GI_IRESET14. carve_frame 32%nat STK.
  (* GzI/GiReset2.ireset14_spec's script: entry, frame, inflateStateCheck *)
  do 8 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 6 zs. br_false.
  (* wbits = reqbits: no window free *)
  do 3 zs. br_true.
  do 4 zs.
  (* inflateResetKeep: inflateStateCheck again *)
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 4 zs. br_false.
  do 10 zs. br_false.
  do 2 zs.
  do 12 zs.
  apply (rw_cells_merge psegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA.
  cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA.
  do 6 zs.
  do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. unfold lr_post. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [| split; [exact GA| exact GT]].
  unfold gi_pub, Z_ZCALLOC, Z_ZCFREE, gi_dt14; cbn [app].
  eapply gi_cells_recast; [exact ZS| |].
  - pose proof ZS as Z'. destruct Z' as [[W _] _]. cbn [cells_wf cell_wf] in W |- *.
    repeat match type of W with _ /\ _ => let A := fresh "Wa" in destruct W as [A W] end.
    repeat split; try exact I; try assumption.
    rewrite length_app, length_le4. lia.
  - cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma lr_rw_cells_app : forall m A cs1 cs2,
  rw_cells psegs m A (cs1 ++ cs2) <->
  rw_cells psegs m A cs1 /\ rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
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

Lemma lr_outside_app : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[a b] W1 IH]; intros W2 x H; cbn [app outside] in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [H3 H4]. split; [split; assumption| exact H4].
Qed.

Section Contracts.
Context {St ptr DS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

(** inflateInit2 at the stronger relation: its post gives the two added conjuncts. *)
Lemma iinit2_spec_L : forall init2_stack,
  iinit2_spec psegs gops init2_stack addr (zri addr) i_tin i_tout iblocks env frame ->
  iinit2_spec psegs gops init2_stack addr (zriL addr) i_tin i_tout iblocks env frame.
Proof.
  intros init2_stack H. unfold iinit2_spec in *.
  intros O S ni ai ti no ao to p1 p2 jmsg jstate jrest Kx HD HO HS.
  eapply call_contract_mono; [| exact (H O S ni ai ti no ao to p1 p2 jmsg jstate jrest Kx HD HO HS)].
  intros r s' m' a0'. destruct r as [i|rc]; [| intros Hr; exact Hr].
  intros (E0 & T1 & T2 & ZH & ZR & DJ & POS & APART).
  split; [exact E0|]. split; [exact T1|]. split; [exact T2|]. split; [exact ZH|].
  split; [| split; [exact DJ| split; [exact POS| exact APART]]].
  unfold owned_in in HO. apply Forall_cons_iff in HO. destruct HO as [(lo' & hi' & Hin & H1 & H2) _].
  cbn [fst snd] in H1, H2.
  unfold fp_of in APART, POS. cbn [iblocks map fst snd] in APART, POS.
  apply Forall_cons_iff in APART. destruct APART as [AP _].
  apply Forall_cons_iff in POS. destruct POS as [[P0 _] _]. cbn [fst] in P0.
  rewrite Forall_forall in AP. specialize (AP _ Hin). cbn [fst snd] in AP.
  split; [exact ZR|]. split; [lia | exact P0].
Qed.

(** inflateEnd at the stronger relation: a stronger precondition. *)
Lemma iend_spec_L : forall end_stack,
  iend_spec psegs gops end_stack addr (zri addr) iblocks env frame ->
  iend_spec psegs gops end_stack addr (zriL addr) iblocks env frame.
Proof.
  intros end_stack H. unfold iend_spec in *.
  intros O S ni ai ti no ao to i p1 p2 Kx DJ OW SEP S0 POS.
  specialize (H O S ni ai ti no ao to i p1 p2 Kx DJ OW SEP S0 POS).
  unfold call_contract in *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  apply (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m c s lo Henv); [| exact Hlo | exact Hsp | exact Hfc].
  destruct Hpre as (ZH & [ZR _] & E & KO). exact (conj ZH (conj ZR (conj E KO))).
Qed.

(* ------------------------------------------------------------------------- *)
(* inflateReset's contract at the light relation                              *)
(* ------------------------------------------------------------------------- *)

Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable reset_stack : Z.
(** the env laws, as PlainE0/GzI/IBridge *)
Hypothesis L_mi : law_mem_inv psegs env.
Hypothesis L_stk : law_stk psegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write psegs addr env frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_lo : law_lo_img env 0x60000.
Hypothesis L_sp : law_sp_bound env.
(** the light model's reset keeps the handle, and the reset's stack budget (frame 32) *)
Hypothesis GRESET : forall i, gi_reset gops i = i.
Hypothesis STK_RESET : 32 <= reset_stack.

Lemma lr_owned_bounds : forall c s m O sp tp lo a b, env c s m O sp tp lo -> owned_in addr O [(a, b)] -> b <= lo.
Proof.
  intros c s m O sp tp lo a b E OW. pose proof (L_heap _ _ _ _ _ _ _ E) as HB.
  rewrite Forall_forall in HB. unfold owned_in in OW. apply Forall_cons_iff in OW.
  destruct OW as [(lo' & hi' & Hin & H1 & H2) _]. cbn [fst snd] in H1, H2.
  specialize (HB _ Hin). cbn [fst snd] in HB. lia.
Qed.

Lemma lr_outside_owned : forall O W x, owned_in addr O W -> outside (fp_of addr O) x -> outside W x.
Proof.
  intros O W. induction W as [|[a b] W IH]; intros x OW Ho; [exact I|].
  apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) OW]. cbn [fst snd] in H1, H2.
  split; [| exact (IH x OW Ho)].
  pose proof (GzCall.outside_mem _ _ _ x Hin Ho). lia.
Qed.

Lemma lr_kx_stack : forall c s m O sp tp lo Kx, env c s m O sp tp lo -> kx_off addr O sp Kx ->
  disj_all [(lo, bv_unsigned sp)] Kx.
Proof.
  intros c s m O sp tp lo Kx E HK. pose proof (L_sep _ _ _ _ _ _ _ E) as SEP. rewrite Forall_forall in SEP.
  unfold disj_all. unfold kx_off in HK. refine (Forall_impl _ _ HK). intros [a b] [OW|H]; cbn [fst snd disjoint_from] in *.
  - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
    cbn [fst snd] in H1, H2. specialize (SEP _ Hin). cbn [fst snd] in SEP. split; [lia| exact I].
  - split; [lia| exact I].
Qed.

Theorem ireset_spec_L :
  GzReadCallsG.ireset_spec psegs gops reset_stack addr (zriL addr) i_tin i_tout iblocks env frame.
Proof.
  unfold GzReadCallsG.ireset_spec. intros O S ni ai no ao i p1 p2 Kx DJ OWS S0.
  unfold call_contract.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZH & (ZR & SEPI & IPOS) & -> & KO) LOSP SP16 FRM.
  rewrite GRESET. rewrite ?gret_mret. apply implM_ret.
  pose proof SEPI as SEPI0.
  unfold ZSTREAM_SIZE in *. unfold i_tin, i_tout in *. unfold GI_STATE_SIZE in SEPI.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB. pose proof (L_lo _ _ _ _ _ _ _ ENV) as LOI.
  pose proof (lr_owned_bounds _ _ _ _ _ _ _ _ _ ENV OWS) as SLO.
  pose proof (L_heap _ _ _ _ _ _ _ ENV) as HB.
  unfold fp_of in HB. rewrite map_app in HB. apply Forall_app in HB. destruct HB as [_ HB].
  cbn [iblocks map fst snd] in HB. apply Forall_cons_iff in HB. destruct HB as [HBi _].
  cbn [fst snd] in HBi. unfold GI_STATE_SIZE in HBi.
  unfold zri, zriG, gi_repG, gi_stateG in ZR.
  destruct ZR as ((v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & GA & GT) & (jdt & jrs & ZQ)).
  assert (ZS : rw_cells psegs m S (gi_pub ni ai 0 no ao 0 p1 p2 ++ gi_privG Z_ZCALLOC Z_ZCFREE (addr i) jdt jrs)).
  { apply lr_rw_cells_app. split; [exact ZH|].
    replace (S + Z.of_nat (cells_size (gi_pub ni ai 0 no ao 0 p1 p2))) with (S + 48) by reflexivity. exact ZQ. }
  unfold gi_privG in ZS.
  eapply evt_mono; [exact (lr_walk S (addr i) lo ni ai 0 no ao 0 p1 p2 jdt jrs v32 v92 v96 v100 v120 v124 v128 v132 v136 v140 vwas padT
                             ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                             STK ltac:(lia) ltac:(lia) ZS GA GT S0 SLO ltac:(lia) IPOS ltac:(lia) SEPI MI)|].
  intros ms' (w0 & w1 & w2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & m' & -> & MU' & WM' & MI' & STK' & ZS' & GA' & GT').
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (O ++ iblocks i)) m m').
  { eapply munch_weaken; [| exact MU']. intros x [H1 H2].
    pose proof (lr_outside_owned (O ++ iblocks i) _ x OWS H2) as [HS _].
    unfold fp_of in H2. rewrite map_app in H2. apply lr_outside_app in H2. destruct H2 as [_ H2].
    cbn [iblocks map fst snd outside] in H2. unfold GI_STATE_SIZE in H2.
    cbn [outside]. repeat split; lia. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MUo WM' MI') as [ENV' FRo].
  assert (DJs : disj_all [(lo, bv_unsigned sp)] Kx) by exact (lr_kx_stack _ _ _ _ _ _ _ Kx ENV KO).
  assert (DJ4 : disj_all [(lo, bv_unsigned sp); (S, S + 112); (addr i, addr i + 168); (addr i + 7160, addr i + 7168)] Kx).
  { unfold disj_all in DJ, DJs |- *. rewrite Forall_forall in DJ, DJs |- *. intros iv Hiv.
    specialize (DJ _ Hiv). specialize (DJs _ Hiv). cbn [fp_of iblocks map fst snd disjoint_from] in DJ, DJs |- *.
    unfold GI_STATE_SIZE in DJ. destruct DJ as (D1 & D2 & _). destruct DJs as (D0 & _).
    repeat split; try exact I; lia. }
  apply lr_rw_cells_app in ZS'. destruct ZS' as [ZH' ZQ'].
  replace (S + Z.of_nat (cells_size (gi_pub ni ai 0 no ao 0 p1 p2))) with (S + 48) in ZQ' by reflexivity.
  unfold gz_post. exists w0, w1, w2, (wz 0), c1, c2, c3, c4, c5, c6, c7, w3, w4, w5, w6, F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|]. split; [exact ENV'|]. split; [exact FRo|].
  split; [exact (GzCall.disj_all_keeps psegs _ Kx m m' MU' WM' DJ4)|].
  cbv beta. split; [apply bv_eq; vm_compute; reflexivity|]. split; [reflexivity|].
  split; [exists p1, p2; exact ZH'|].
  split; [| split; [exact SEPI0| exact IPOS]].
  unfold zri, zriG, gi_repG, gi_stateG. split.
  - exists v32, v92, v96, v100, v120, v124, v128, v132, v136, v140, vwas, padT. split; [exact GA'| exact GT'].
  - exists (gi_dt14 jdt), jrs. exact ZQ'.
Qed.

End Contracts.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A09_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflatePrimeBodyA SA_A05_proof_1 SA_A05_proof_2 CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA A_u16f A_zsiteSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Module Q := DeflatePrimeBodyA.
#[local] Abbreviation M := Q.mU16_09.
#[local] Abbreviation vset_pc := VmCells.set_pc.
#[local] Abbreviation amem_rng := LayoutA.amem_rng.
Section Read.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
#[local] Abbreviation ctx09 := (Q.ctx09 resv).
#[local] Abbreviation st09c := (Q.st09c LR HP AI).
#[local] Abbreviation room09 := Q.room09.
#[local] Abbreviation u8D09 := Q.u8D09.
#[local] Abbreviation wres09 := Q.wres09.
Lemma room_pc d0 k d pc : room09 d0 k d -> d_pc d<=pc<=d_fe d -> vm_wf d -> room09 d0 k (sd_pc d pc).
Proof.
  intros (ar & gz & mf & di) bounds wf.
  assert (wf':vm_wf (sd_pc d pc)) by (destruct wf;constructor;dvcbnA;try assumption;lia).
  refine (conj ar (conj gz (conj _ _))).
  - destruct mf;constructor;dvcbnA;first [assumption|lia].
  - destruct di;constructor;first [exact wf'|assumption].
Qed.
Lemma byte : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (hw : word),
    ctx09 F FB sv -> st09c F FB RNG d s m c sv hw -> 0 < zlength (d_prog d) ->
    exists P : list byte,
      VAT psegsAS m (V_A F) c /\ u8ro psegsAS m (mv_prog c) P /\ mem_inv psegsAS m /\ u8_pre (V_A F) c P
      /\ 0 < mv_prog_len c /\ shz0 psegsAS m (V_A F) VSIZE /\ shz psegsAS m (mv_prog c) (mv_prog_len c)
      /\ amem_rng (V_A F) VSIZE /\ amem_rng (mv_prog c) (mv_prog_len c)
      /\ rng RNG (V_A F) VSIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) VSIZE))
      /\ rng RNG (mv_prog c) (mv_prog_len c)
      /\ rng RNG (shadow_of (mv_prog c)) (Z.of_nat (nshz (mv_prog c) (mv_prog_len c)))
      /\ fst (u8D09 d) = u8_val c P /\ 0 <= u8_val c P < 256
      /\ (forall (d0 : DS) (k : Z), room09 d0 k d -> room09 d0 k (snd (u8D09 d)))
      /\ (forall w pv, wres09 w d c pv hw -> wres09 w (snd (u8D09 d)) (vset_pc c (u8_pc c)) pv hw)
      /\ forall m' : mem,
           VAT psegsAS m' (V_A F) (vset_pc c (u8_pc c)) -> u8ro psegsAS m' (mv_prog c) P -> mem_inv psegsAS m' ->
           shz0 psegsAS m' (V_A F) VSIZE -> shz psegsAS m' (mv_prog c) (mv_prog_len c) ->
           munch [(V_A F + 16, V_A F + 24)] m m' -> wmono psegsAS m m' ->
           st09c F FB RNG (snd (u8D09 d)) s m' (vset_pc c (u8_pc c)) sv hw
           /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m'.
Proof.
  intros F FB R d s m c sv hw ctx state live. pose proof ctx as (ok & top & fake & len & reserved).
  destruct state as (fp & inv & ((lo & mid & df) & cell) & fk).
  pose proof (ProgramInputA.available LR HP AI F FB R d s m c ok top fake fp inv live) as
    (vat & data & mi & pre & stack & depth & high & apart & endp & plen & bound & shadow & psh & vr & pr & vi & sr & ir & vf & vs & pf & ps & rel & wf).
  destruct (SA_A05_proof_2.cursor8_model05 HP _ _ d c rel wf) as (model & pc).
  exists (to_bytes (d_prog d)). change (u8D09 d = (u8_val c (to_bytes (d_prog d)),sd_pc d (u8_pc c))) in model.
  rewrite model. cbn [fst snd]. repeat first [split;[assumption|] | split;[reflexivity|]].
  split;[apply u8_val_range|]. split.
  - intros d0 k room. exact (room_pc _ _ _ _ room pc wf).
  - split.
    + intros w pv src. destruct w as [[[[slot n] z] ds]|];exact src.
    + intros m' vat' data' mi' sh' ps' mu wm.
      destruct (LocalCursorA.advance LR HP AI ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
        ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame) ltac:(CoreCallsA.operation_frame)
        F FB R d s m m' c sv lo mid (u8_pc c) 16 ok top fake len inv df fk ltac:(lia) pc vat'
        ltac:(intros a outside_;apply mu;cbn [LocalCursorA.writes outside] in *;tauto) wm mi')
        as (inv' & df' & fk' & kept).
      split;[|exact kept]. refine (conj fp (conj inv' (conj (conj (ex_intro _ lo (ex_intro _ mid df')) _) fk'))).
      eapply rw_cells_transport;[exact cell|exact mu|exact wm|].
      pose proof ok as (_ & LO & LS & SPAB & AB47 & _ & _ & _ & _ & _ & _ & _ & _ & _ & RV & IMG & _). unfold ARM_STACK_A,SA_DS_FRAME in *.
      destruct inv as (la & lbl & er & _ & _ & _ & _ & _ & heap & _).
      assert (VT:V_A F+SA_V_SIZE<=ATOP).
      { change (V_A (arm_ctxA F FB)+SA_V_SIZE<=ATOP). eapply A_zsiteSA.zV_topSA;[exact (proj1 (ArmFrameKitSA.arm_site_ofSA F FB ok fake))|exact heap]. } unfold SA_V_SIZE in *. cbn [disjoint_from cells_size csize]. repeat split; try exact I;lia.
Qed.
End Read.

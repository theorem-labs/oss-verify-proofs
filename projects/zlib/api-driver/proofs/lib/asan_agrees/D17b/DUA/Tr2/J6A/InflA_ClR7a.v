(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_ClR7a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4: the three destructure patterns follow the 1.4 relations (iclr 23 conjuncts, iclE
   17, iclf 26); nothing else changed from the 1.3.1 text.
   ASan inflate() G4, CODELENS over the relation, part 7 (       ,           ): one trip of the loop (iclr_trip,
   against codelens_body: the decode, then a literal or a repeat and its end) and the loop (iclr_loop, against
   codelens_while: trips while have < nlen + ndist, each raising have, IbA_ClM2a.codelens_body_have), ending at the
   loop's end (iclE), at BAD's arm (a repeat refused: run_postA) or at inf_leave (leave_postA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_ClM2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_G4Lb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6A Require Import InflA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR5b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_ClR6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma codelens_while_done : forall (k : nat) (w : iw), is_nlen (w_s w) + is_ndist (w_s w) <= is_have (w_s w) ->
  codelens_while k w = ARun tt w.
Proof.
  intros [|k] w H; [reflexivity|]. cbn [codelens_while]. cbv beta iota delta [abind gs aret].
  rewrite (proj2 (Z.ltb_ge _ _) H). reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Loop.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.

  (** a trip's end from the fill's head, over the cl_end it runs *)
  Lemma tail_rel : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte)
                          (len copy : Z) (wb : iw),
    iclf v w0 M0 w R M len copy -> w_s w = w_s wb ->
    (forall w', cl_end (Some (len, copy)) w = ARun true w' -> ia_clinv (w_s w')) ->
    is_nlen (w_s wb) + is_ndist (w_s wb) <= 316 ->
    match cl_end (Some (len, copy)) w with
    | ARun true w' => exists R' M',
        (mstepsF s6a_segs RNG (mkst R (zw icl_F) M s6a_rom) (mkst R' (zw icl_H) M' s6a_rom)
         /\ iclr v w0 M0 w' R' M' /\ is_have (w_s w') < is_nlen (w_s w') + is_ndist (w_s w'))
        \/ (mstepsF s6a_segs RNG (mkst R (zw icl_F) M s6a_rom) (mkst R' (zw icl_E) M' s6a_rom) /\ iclE v w0 M0 w' R' M')
    | ARun false w' => exists R' M',
        mstepsF s6a_segs RNG (mkst R (zw icl_F) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
        /\ run_postA v w0 M0 w' R' M' /\ is_mode (w_s w') = BAD
    | ALeave _ => False
    | ARet _ _ => False
    end.
  Proof using C FP.
    intros w0 M0 w R M len copy wb HF Ews HCI Hnn.
    pose proof HF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & CI
                      & Hlt & Hcp & Hlen).
    destruct (iclf_end v C RNG FP w0 M0 w R M len copy HF) as (TOK & TBAD).
    destruct (Z_le_gt_dec (is_have (w_s w) + copy) (is_nlen (w_s w) + is_ndist (w_s w))) as [Hok|Hbad].
    - rewrite (end_ok len copy w Hok).
      pose proof (HCI _ (end_ok len copy w Hok)) as CI'. cbn [w_s wset_s] in CI'.
      destruct (TOK Hok CI') as (R' & M' & P). exists R', M'.
      pose proof CI as (CnL & CnD & CH & _).
      assert (Eh : is_have (w_s (wset_s w (rep_fillf copy len (w_s w)))) = is_have (w_s w) + copy)
        by (cbn [w_s wset_s]; rewrite rep_fillf_eq by lia; reflexivity).
      assert (En : is_nlen (w_s (wset_s w (rep_fillf copy len (w_s w)))) + is_ndist (w_s (wset_s w (rep_fillf copy len (w_s w))))
                   = is_nlen (w_s w) + is_ndist (w_s w))
        by (cbn [w_s wset_s]; rewrite rep_fillf_eq by lia; reflexivity).
      revert P. destruct (Z.ltb_spec (is_have (w_s w) + copy) (is_nlen (w_s w) + is_ndist (w_s w))) as [Hl|Hg];
        intros (MS & P); [left | right].
      + split; [exact MS|]. split; [exact P | lia].
      + split; [exact MS | exact P].
    - rewrite (end_bad len copy w ltac:(lia)).
      destruct (TBAD ltac:(lia)) as (R' & M' & MS & P). exists R', M'.
      split; [exact MS|]. split; [exact P | reflexivity].
  Qed.

  (** one trip *)
  Lemma iclr_trip : forall (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    iclr v w0 M0 w R M -> is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
    match codelens_body w with
    | ARun true w' => exists R' M',
        (mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R' (zw icl_H) M' s6a_rom)
         /\ iclr v w0 M0 w' R' M' /\ is_have (w_s w') < is_nlen (w_s w') + is_ndist (w_s w'))
        \/ (mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R' (zw icl_E) M' s6a_rom) /\ iclE v w0 M0 w' R' M')
    | ARun false w' => exists R' M',
        mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
        /\ run_postA v w0 M0 w' R' M' /\ is_mode (w_s w') = BAD
    | ALeave wl => exists R' M',
        mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R' (zw pca_leave) M' s6a_rom)
        /\ leave_postA v w0 M0 wl R' M'
    | ARet _ _ => False
    end.
  Proof using C FP.
    intros w0 M0 w R M HR Hlt.
    pose proof HR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & CI).
    pose proof CI as (CnL & CnD & CH & _).
    pose proof (iclr_dec v C RNG FP w0 M0 w R M HR Hlt) as D.
    assert (HCI : forall c w', codelens_body w = ARun c w' -> ia_clinv (w_s w'))
      by (intros c w' E; exact (codelens_body_iaclinv w w' c CI Hlt E)).
    rewrite codelens_body_eq in HCI |- *. unfold abind at 1 in HCI. unfold abind at 1.
    destruct (DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w)) w) as [here wd | wl | rc wl] eqn:ED;
      [| exact D | exact D].
    destruct D as (R1 & M1 & MS1 & HC).
    pose proof (decode_ws _ _ _ _ _ _ _ ED) as Ews.
    destruct (Z_lt_le_dec (code_val here) 16) as [V|V].
    - (* a literal *)
      rewrite (rest_lit here wd V) in HCI |- *.
      pose proof (HCI true _ eq_refl) as CI'.
      destruct (iclc_lit v C RNG FP w0 M0 wd R1 M1 here HC V CI') as (R2 & M2 & H2).
      exists R2, M2.
      assert (Eh : is_have (w_s (litw here wd)) = is_have (w_s wd) + 1).
      { unfold litw, dropw. cbn [w_s wset_s wset_r is_have iset_have iset_lens]. apply wrap32_id. rewrite Ews. lia. }
      assert (En : is_nlen (w_s (litw here wd)) + is_ndist (w_s (litw here wd)) = is_nlen (w_s wd) + is_ndist (w_s wd))
        by reflexivity.
      revert H2. destruct (Z.ltb_spec (is_have (w_s (litw here wd))) (is_nlen (w_s wd) + is_ndist (w_s wd))) as [Hl|Hg];
        intros (MS2 & P); [left | right].
      + split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|]. split; [exact P | lia].
      + split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact P].
    - (* a repeat *)
      rewrite (rest_rep here wd V) in HCI |- *. unfold abind at 1 in HCI. unfold abind at 1.
      assert (Hnn : is_nlen (w_s wd) + is_ndist (w_s wd) <= 316) by (rewrite Ews; lia).
      destruct (Z.eq_dec (code_val here) 16) as [V16|V16]; [| destruct (Z.eq_dec (code_val here) 17) as [V17|V17]].
      + pose proof (iclc_r16 v C RNG FP w0 M0 wd R1 M1 here HC V16) as P.
        destruct (cl_need here wd) as [[[len copy]|] w2 | wl | rc wl] eqn:EN; try exact P; try contradiction.
        * destruct P as (R2 & M2 & MS2 & HF2).
          pose proof (cl_need_some _ _ _ _ _ EN) as (_ & Ew2).
          pose proof (tail_rel w0 M0 w2 R2 M2 len copy wd HF2 Ew2 (fun w' E => HCI true w' E) Hnn) as T.
          destruct (cl_end (Some (len, copy)) w2) as [[|] w3 | w3 | rc w3]; try contradiction.
          -- destruct T as (R3 & M3 & [(MS3 & P3 & L3) | (MS3 & P3)]); exists R3, M3; [left | right].
             ++ split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
                split; [exact P3 | exact L3].
             ++ split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact P3].
          -- destruct T as (R3 & M3 & MS3 & P3 & B3). exists R3, M3.
             split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
             split; [exact P3 | exact B3].
        * destruct P as (R2 & M2 & MS2 & P2). rewrite end_none.
          exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
          split; [exact P2 | exact (cl_need_none _ _ _ EN)].
        * destruct P as (R2 & M2 & MS2 & P2). exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact P2].
      + pose proof (iclc_r17 v C RNG FP w0 M0 wd R1 M1 here HC V17) as P.
        destruct (cl_need here wd) as [[[len copy]|] w2 | wl | rc wl] eqn:EN; try exact P; try contradiction.
        * destruct P as (R2 & M2 & MS2 & HF2).
          pose proof (cl_need_some _ _ _ _ _ EN) as (_ & Ew2).
          pose proof (tail_rel w0 M0 w2 R2 M2 len copy wd HF2 Ew2 (fun w' E => HCI true w' E) Hnn) as T.
          destruct (cl_end (Some (len, copy)) w2) as [[|] w3 | w3 | rc w3]; try contradiction.
          -- destruct T as (R3 & M3 & [(MS3 & P3 & L3) | (MS3 & P3)]); exists R3, M3; [left | right].
             ++ split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
                split; [exact P3 | exact L3].
             ++ split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact P3].
          -- destruct T as (R3 & M3 & MS3 & P3 & B3). exists R3, M3.
             split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
             split; [exact P3 | exact B3].
        * destruct P as (R2 & M2 & MS2 & P2). exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact P2].
      + pose proof (iclc_r18 v C RNG FP w0 M0 wd R1 M1 here HC ltac:(lia)) as P.
        destruct (cl_need here wd) as [[[len copy]|] w2 | wl | rc wl] eqn:EN; try exact P; try contradiction.
        * destruct P as (R2 & M2 & MS2 & HF2).
          pose proof (cl_need_some _ _ _ _ _ EN) as (_ & Ew2).
          pose proof (tail_rel w0 M0 w2 R2 M2 len copy wd HF2 Ew2 (fun w' E => HCI true w' E) Hnn) as T.
          destruct (cl_end (Some (len, copy)) w2) as [[|] w3 | w3 | rc w3]; try contradiction.
          -- destruct T as (R3 & M3 & [(MS3 & P3 & L3) | (MS3 & P3)]); exists R3, M3; [left | right].
             ++ split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
                split; [exact P3 | exact L3].
             ++ split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact P3].
          -- destruct T as (R3 & M3 & MS3 & P3 & B3). exists R3, M3.
             split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
             split; [exact P3 | exact B3].
        * destruct P as (R2 & M2 & MS2 & P2). exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact P2].
  Qed.

  (** the loop *)
  Lemma iclr_loop : forall (k : nat) (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word)
                           (M : word -> option byte),
    iclr v w0 M0 w R M -> is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) ->
    is_nlen (w_s w) + is_ndist (w_s w) - is_have (w_s w) <= Z.of_nat k ->
    match codelens_while k w with
    | ARun _ w' => exists R' M',
        (mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R' (zw icl_E) M' s6a_rom) /\ iclE v w0 M0 w' R' M')
        \/ (mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R' (zw (pca_arm BAD)) M' s6a_rom)
            /\ run_postA v w0 M0 w' R' M' /\ is_mode (w_s w') = BAD)
    | ALeave wl => exists R' M',
        mstepsF s6a_segs RNG (mkst R (zw icl_H) M s6a_rom) (mkst R' (zw pca_leave) M' s6a_rom)
        /\ leave_postA v w0 M0 wl R' M'
    | ARet _ _ => False
    end.
  Proof using C FP.
    induction k as [|k IH]; intros w0 M0 w R M HR Hlt Hk; [lia|].
    pose proof HR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & CI).
    pose proof CI as (CnL & CnD & CH & _).
    cbn [codelens_while]. cbv beta iota delta [abind gs aret]. rewrite (proj2 (Z.ltb_lt _ _) Hlt).
    pose proof (iclr_trip w0 M0 w R M HR Hlt) as T.
    destruct (codelens_body w) as [[|] w' | wl | rc wl] eqn:EB; try exact T.
    - destruct (codelens_body_have w w' ltac:(lia) ltac:(lia) EB) as (Hh' & En' & Ed').
      destruct T as (R1 & M1 & [(MS1 & HR1 & Hlt1) | (MS1 & HE1)]).
      + pose proof (IH w0 M0 w' R1 M1 HR1 Hlt1 ltac:(lia)) as P.
        destruct (codelens_while k w') as [u w'' | wl | rc wl]; try exact P.
        * destruct P as (R2 & M2 & [(MS2 & P2) | (MS2 & P2 & B2)]); exists R2, M2; [left | right].
          -- split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact P2].
          -- split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|]. split; [exact P2 | exact B2].
        * destruct P as (R2 & M2 & MS2 & P2). exists R2, M2.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact P2].
      + pose proof HE1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hge).
        rewrite (codelens_while_done k w' Hge). exists R1, M1. left. split; [exact MS1 | exact HE1].
    - destruct T as (R1 & M1 & MS1 & P1 & B1). exists R1, M1. right. split; [exact MS1|]. split; [exact P1 | exact B1].
  Qed.
End Loop.
End FXG.

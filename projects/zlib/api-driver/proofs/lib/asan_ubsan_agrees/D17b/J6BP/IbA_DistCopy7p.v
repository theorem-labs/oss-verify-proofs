(*         (ZIB_P,           ): the P twin of        's                   on the plain dsl build: one trip of the copy
   loop with room left (ROOM does nothing), over the relation: path A or B (IbA_DistCopy1p), then the byte loop and the
   trip's end (IbA_DistCopy6p). Between trips s8 is not 24 (IBFIXL); at the dispatch it is (IBFIX). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbA_DistSp IbA_DistCopy0p
  IbA_DistCopy1p IbA_DistCopy5p IbA_DistCopy6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Trip.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* zlib 1.4 (                 , STATEMENT EDITS in this text, as IbA_DistCopy1p / 6p): the trips run from the
     loop's top dc_T = + 0xdb4 with IBFIXM (IBFIX but s11) and the spill cell FR + 8 = strm *)
  (** what a trip from the loop's top gives when the model goes on (b2 = the trip's state) *)
  Definition dc_post (b b2 : ibst) (M R' M' : _) (pc' : Z) : Prop :=
    ib_mframe v M M' /\ (exists I2, IBMEM v b2 I2 M') /\ IBFIXM v R' /\ IBVARS v (b_w b2) R'
    /\ cell DPImg.psegs M' (bc_S v + 108) 4 (is_length (w_s (b_w b2)))
    /\ cell DPImg.psegs M' (bc_S v + 112) 4 (is_offset (w_s (b_w b2)))
    /\ cell DPImg.psegs M' (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v)
    /\ is_length (w_s (b_w b2)) < is_length (w_s (b_w b))
    /\ (is_length (w_s (b_w b2)) <> 0 -> pc' = dc_T /\ DI v b2)
    /\ (is_length (w_s (b_w b2)) = 0 -> pc' = pcb_disp /\ getr R' 10 = zw (is_mode (w_s (b_w b2))) /\ IBFIX v R').

  Lemma dc_trip_left : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIXM v R -> IBVARS v (b_w b) R -> DI v b -> 0 < ir_left (w_r (b_w b)) ->
    cell DPImg.psegs M (bc_S v + 108) 4 (is_length (w_s (b_w b))) ->
    cell DPImg.psegs M (bc_S v + 112) 4 (is_offset (w_s (b_w b))) ->
    cell DPImg.psegs M (bc_sp v - IB_FRAME + 8) 8 (bc_ZP v) ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw dc_T) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ dc_post b (bset_w b (match_copy_trip (b_w b))) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV HD Hl C92 C96 C8.
    pose proof C as C'.
    destruct C' as [_ Csp _ CS _ CW _ DfS _ _ _ _ _ _ DSW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
    destruct CS as (CS1 & CS2 & CS3). destruct CW as (CW1 & CW2 & CW3).
    pose proof HM as HM'. destruct HM' as [_ _ _ Mws _ _ _ _ _ _ _ _ _ _ _ _ _ MmS _ _ _].
    pose proof HF as (F2 & F26 & F22 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    pose proof HD as (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
    assert (Ho : is_offset (w_s (b_w b)) <= is_wsize (w_s (b_w b))) by (destruct (_ <? _); lia).
    assert (HMs : forall bs : list byte, Z.of_nat (length bs) = 4 ->
                  IBMEM v b I0 (wbytes M (zw (bc_S v + 108)) bs))
      by (intros bs Hbs; apply ibmem_sfree; [exact C | exact HM | right; left; lia]).
    assert (MF : forall x, ib_mframe v M (wbytes M (zw (bc_S v + 108)) (Z_to_le_bytes 4 x)))
      by (intros x; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; lia).
    assert (WS : forall x : word, bc_S v + 108 <= bv_unsigned x < bc_S v + 112 -> M x <> None)
      by (intros x Hx; apply MmS; lia).
    destruct (mct_cases v b HD Hl) as [(A & EA) | (B & EB)].
    - (* path A: from = put + (wsize - offset) *)
      rewrite EA.
      set (cp := Z.min (ir_left (w_r (b_w b)) - (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))))
                       (is_length (w_s (b_w b)))) in *.
      assert (Hcp : 1 <= cp <= ir_left (w_r (b_w b)) - (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)))
                    /\ cp <= is_length (w_s (b_w b))) by (subst cp; lia).
      destruct (dc_pathA M R (bc_S v) (bc_W v + ir_put (w_r (b_w b))) (is_wsize (w_s (b_w b))) (is_offset (w_s (b_w b)))
                  (is_length (w_s (b_w b))) (ir_left (w_r (b_w b))) F26 V19 V27 CS1 CS2 CS3 ltac:(lia) ltac:(lia)
                  ltac:(fold cp; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A Mws C96 C92 WS)
        as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_24 & FR1).
      fold cp in MS1, R1_11, R1_12.
      destruct (dc_go v C b I0 R1 (wbytes M (zw (bc_S v + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp)))
                  (ir_put (w_r (b_w b)) + (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)))) cp
                  (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))) 0
                  (HMs (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp)) ltac:(rewrite length_Z_to_le_bytes; reflexivity))
                  ltac:(unfold IBFIXM; rewrite !FR1 by reflexivity; exact HF)
                  ltac:(rewrite FR1 by reflexivity; exact V18) ltac:(rewrite FR1 by reflexivity; exact V21)
                  ltac:(rewrite FR1 by reflexivity; exact V20) ltac:(rewrite Z.sub_0_r; exact R1_10) R1_11 R1_12
                  ltac:(rewrite FR1 by reflexivity; exact V27) R1_24
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D4 ltac:(lia) ltac:(lia) ltac:(lia) D1 ltac:(lia)
                  D10 D11 ltac:(apply cell_write_same; lia)
                  ltac:(apply cell_write_other; [exact C96 | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia)
                  ltac:(unfold IB_FRAME in *; apply cell_write_other; [exact C8 | ..];
                        rewrite ?length_Z_to_le_bytes; cbn; lia))
        as (R2 & M2 & pc2 & MS2 & MF2 & HM2 & HF2 & HV2 & C92' & C96' & C8' & Pm & Pd).
      destruct (di_mct v b (ir_put (w_r (b_w b)) + (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)))) cp HD
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (DI2 & El2).
      exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
      unfold dc_post. split; [eapply ib_mframe_trans; [apply MF | exact MF2]|].
      split; [exists I0; exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
      rewrite El2.
      split; [exact C92'|]. split; [exact C96'|]. split; [exact C8'|]. split; [lia|].
      split; [intros Hne; split; [exact (Pm Hne) | split; [rewrite El2; lia | exact DI2]]|].
      intros Hz. destruct (Pd Hz) as (-> & Q10 & QF).
      split; [reflexivity|]. split; [rewrite Q10; f_equal; exact (eq_sym D1) | exact QF].
    - (* path B: from = put - offset *)
      rewrite EB.
      set (cp := Z.min (ir_left (w_r (b_w b))) (is_length (w_s (b_w b)))) in *.
      assert (Hcp : 1 <= cp <= ir_left (w_r (b_w b)) /\ cp <= is_length (w_s (b_w b))) by (subst cp; lia).
      destruct (dc_pathB M R (bc_S v) (bc_W v + ir_put (w_r (b_w b))) (is_wsize (w_s (b_w b))) (is_offset (w_s (b_w b)))
                  (is_length (w_s (b_w b))) (ir_left (w_r (b_w b))) F26 V19 V27 CS1 CS2 CS3 ltac:(lia) ltac:(lia)
                  ltac:(fold cp; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) B Mws C96 C92 WS)
        as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_24 & FR1).
      fold cp in MS1, R1_11, R1_12.
      destruct (dc_go v C b I0 R1 (wbytes M (zw (bc_S v + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp)))
                  (ir_put (w_r (b_w b)) - is_offset (w_s (b_w b))) cp 0 (is_offset (w_s (b_w b)))
                  (HMs (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp)) ltac:(rewrite length_Z_to_le_bytes; reflexivity))
                  ltac:(unfold IBFIXM; rewrite !FR1 by reflexivity; exact HF)
                  ltac:(rewrite FR1 by reflexivity; exact V18) ltac:(rewrite FR1 by reflexivity; exact V21)
                  ltac:(rewrite FR1 by reflexivity; exact V20) ltac:(rewrite Z.sub_0_l; exact R1_10) R1_11 R1_12
                  ltac:(rewrite FR1 by reflexivity; exact V27) R1_24
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) D4 ltac:(lia) ltac:(lia) ltac:(lia) D1 ltac:(lia)
                  D10 D11 ltac:(apply cell_write_same; lia)
                  ltac:(apply cell_write_other; [exact C96 | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia)
                  ltac:(unfold IB_FRAME in *; apply cell_write_other; [exact C8 | ..];
                        rewrite ?length_Z_to_le_bytes; cbn; lia))
        as (R2 & M2 & pc2 & MS2 & MF2 & HM2 & HF2 & HV2 & C92' & C96' & C8' & Pm & Pd).
      destruct (di_mct v b (ir_put (w_r (b_w b)) - is_offset (w_s (b_w b))) cp HD
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (DI2 & El2).
      exists R2, M2, pc2. split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
      unfold dc_post. split; [eapply ib_mframe_trans; [apply MF | exact MF2]|].
      split; [exists I0; exact HM2|]. split; [exact HF2|]. split; [exact HV2|].
      rewrite El2.
      split; [exact C92'|]. split; [exact C96'|]. split; [exact C8'|]. split; [lia|].
      split; [intros Hne; split; [exact (Pm Hne) | split; [rewrite El2; lia | exact DI2]]|].
      intros Hz. destruct (Pd Hz) as (-> & Q10 & QF).
      split; [reflexivity|]. split; [rewrite Q10; f_equal; exact (eq_sym D1) | exact QF].
  Qed.
End Trip.
End FXG.

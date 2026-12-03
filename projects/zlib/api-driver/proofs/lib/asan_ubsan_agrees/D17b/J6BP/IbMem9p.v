(* ZIB_P, P-CTX (g-residue): the P twin of            (       ), cut by                   the P image's names, the 240-byte
   frame with next at FR + 128, and IbCtx6p.ibframe_agree for the frame cells.        's header follows. *)
(* E24b, IbMem9 (       ): TABLE's last store (mode = LEN at state + 8) over the walk's memory relation, for ANY state
   whose code-table cells and codes array are already in place: bm_tabs then holds at LEN. Stated once for an abstract
   state (as IbMem8.ibmem_gobad), so no arm's kernel check runs ibmem_upd on a composite state. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ToLen.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma ibmem_tolen : forall (b : ibst) (I0 : Z) (M : word -> option byte),
    IBMEM v b I0 M ->
    cell DPImg.psegs M (bc_S v + 120) 8 (ib_codeptr v (is_lencode (w_s (b_w b)))) ->
    cell DPImg.psegs M (bc_S v + 128) 8 (ib_codeptr v (is_distcode (w_s (b_w b)))) ->
    cell DPImg.psegs M (bc_S v + 136) 4 (is_lenbits (w_s (b_w b))) ->
    cell DPImg.psegs M (bc_S v + 140) 4 (is_distbits (w_s (b_w b))) ->
    (forall o, is_lencode (w_s (b_w b)) = CDyn o ->
               cells DPImg.psegs M (bc_S v + 1384) 4 4 1444 (arr_get (is_codes (w_s (b_w b))))) ->
    IBMEM v (bset_w b (wset_s (b_w b) (iset_mode (w_s (b_w b)) LEN))) I0
      (wbytes M (zw (bc_S v + 8)) (Z_to_le_bytes 4 LEN)).
  Proof.
    intros b I0 M HM T1 T2 T3 T4 T5.
    pose proof C as C'.
    destruct C' as [_ _ CZ CS _ _ _ _ _ _ DZS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HM'. destruct HM' as [_ _ Mlast _ _ _ _ _ _ _ _ _ Mzs _ _ _ MmZ MmS _ _ _].
    apply (ibmem_upd v C b I0 M); [exact HM | | | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                                  | reflexivity | | | | | repeat split].
    - unfold ib_updF.
      apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |
                               rewrite length_Z_to_le_bytes; intros y Hy; cbn [in_franges]; lia].
    - intros y Hy. apply wbytes_grows, Hy.
    - cbn [w_s wset_s iset_mode is_mode]. apply cell_write_same; lia.
    - cbn [w_s wset_s iset_mode is_last].
      apply cell_write_other; [exact Mlast | ..]; rewrite ?length_Z_to_le_bytes; lia.
    - cbn [w_c wset_s]. apply cell_write_other; [exact (proj1 Mzs) | ..]; rewrite ?length_Z_to_le_bytes; lia.
    - intros _. cbn [w_s wset_s iset_mode is_lencode is_distcode is_lenbits is_distbits is_codes].
      split; [apply cell_write_other; [exact T1 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [exact T2 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [exact T3 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
      split; [apply cell_write_other; [exact T4 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
      intros o Ho. apply cells_write_other; [exact (T5 o Ho) | cbn; lia | lia | lia | lia
                                            | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia].
  Qed.
End ToLen.
End FXG.

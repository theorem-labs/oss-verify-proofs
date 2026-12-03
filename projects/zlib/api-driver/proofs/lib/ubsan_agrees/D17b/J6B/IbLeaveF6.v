(* E24b, IbLeaveF6 (       ): inf_leave over the walk's relation (IBMEM / IBFIX / IBVARSL), against the model's
   InfBack.back_leave with dsl.c's out() (ZArmsGen.ib_out): IbLeave6's machine pieces composed with IbCb6.ib_out_run. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCb6 IbCtx6 IbLeave6.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*                        (        speed list,            ;     ; proof-only, statements unchanged): the save-slot facts
   [In (r, o) ib_saved] are closed goals; walk the literal list instead of tauto, which searched the whole (large)
   context: Ltac profile, tauto = 93-97% of the file's 77 s u *)
Local Ltac in_lit := cbn; repeat first [left; reflexivity | right].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Section Full.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** the callee-saved registers are the caller's again *)
  Definition ibsaved_ok (R : bvmap 5 word) : Prop :=
    forall r o, In (r, o) ib_saved -> getr R (Z_to_bv 5 r) = getr (bc_R0 v) (Z_to_bv 5 r).

  (** the model's inf_leave: out() of the written part when left < wsize, the Z_BUF_ERROR override *)
  Lemma leave_full_noout : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARSL v (b_w b) R ->
    getr R 26 = zw (ir_ret (w_r (b_w b))) ->
    is_wsize (w_s (b_w b)) <= ir_left (w_r (b_w b)) < 2 ^ 31 -> 0 <= is_wsize (w_s (b_w b)) ->
    0 <= ir_have (w_r (b_w b)) < 2 ^ 31 -> 0 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 64 ->
    exists R' M', msteps s6u_segs (mkst R (zw pcb_leave) M s6u_rom) (mkst R' (getr (bc_R0 v) 1) M' s6u_rom)
      /\ back_leave ZArmsGen.ib_out b = b
      /\ getr R' 10 = zw (ir_ret (w_r (b_w b))) /\ getr R' 2 = zw (bc_sp v) /\ ibsaved_ok R'
      /\ getr R' 3 = getr (bc_R0 v) 3 /\ getr R' 4 = getr (bc_R0 v) 4
      /\ (forall x : word, ~ (bc_ZP v <= bv_unsigned x < bc_ZP v + 12) -> M' x = M x).
  Proof.
    intros b I0 R M HM HF HV H23 Hl Hws Hh Hnx.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW (NI1 & NI2 & NI3 & _) DNf DNZ DNS DNC DNW].
    clear DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OS OW DNf DNZ DNS DNC DNW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct HF as (F2 & F26 & F21 & F9 & F3 & F4). destruct HV as (V10 & V19).
    destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & _).
    assert (AI : forall q : Z, 0 <= bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 q)) < 2 ^ 64)
      by (intros q; pose proof (bv_unsigned_in_range _ (getr (bc_R0 v) (Z_to_bv 5 q))) as X; unfold bv_modulus in X; exact X).
    unfold IB_FRAME in *.
    destruct (leave_noout M R (bc_sp v - 256) (bc_S v) (bc_ZP v) (I0 + ir_next (w_r (b_w b))) (ir_have (w_r (b_w b)))
                (ir_left (w_r (b_w b))) (is_wsize (w_s (b_w b))) (ir_ret (w_r (b_w b)) mod 2 ^ 64)
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 1))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 8)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 9))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 18)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 19))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 20)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 21))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 22)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 23))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 24)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 25))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 26)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 27)))
                F2 F26 V19 V10 ltac:(rewrite zw_mod; exact H23)
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) CZ3 ltac:(lia)
                ltac:(lia) ltac:(lia)
                ltac:(apply Z.mod_pos_bound; lia) Hh Hnx (AI 1) Cret
                (AI 8) (AI 9) (AI 18) (AI 19) (AI 20) (AI 21) (AI 22) (AI 23) (AI 24) (AI 25) (AI 26) (AI 27)
                Mws Mnx F72
                (Fsv 1 248 ltac:(in_lit)) (Fsv 8 240 ltac:(in_lit)) (Fsv 9 232 ltac:(in_lit))
                (Fsv 18 224 ltac:(in_lit)) (Fsv 19 216 ltac:(in_lit)) (Fsv 20 208 ltac:(in_lit))
                (Fsv 21 200 ltac:(in_lit)) (Fsv 22 192 ltac:(in_lit)) (Fsv 23 184 ltac:(in_lit))
                (Fsv 24 176 ltac:(in_lit)) (Fsv 25 168 ltac:(in_lit)) (Fsv 26 160 ltac:(in_lit))
                (Fsv 27 152 ltac:(in_lit))
                ltac:(intros x Hx; apply MmZ; lia))
      as (R' & MS & A10 & A2 & A1 & A8 & A9 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27 & AF).
    exists R', (wbytes (wbytes M (zw (bc_ZP v)) (Z_to_le_bytes 8 (I0 + ir_next (w_r (b_w b))))) (zw (bc_ZP v + 8))
                       (Z_to_le_bytes 4 (ir_have (w_r (b_w b))))).
    split; [rewrite zw_u in MS; exact MS|].
    split; [unfold back_leave; rewrite (proj2 (Z.ltb_ge (ir_left (w_r (b_w b))) (is_wsize (w_s (b_w b)))) ltac:(lia));
            reflexivity|].
    split; [rewrite A10, zw_mod; reflexivity|].
    split; [rewrite A2; f_equal; lia|].
    split.
    { intros q o Hin. cbn in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; rewrite ?zw_u in *; assumption|]); contradiction. }
    split; [rewrite (AF (3%bv : reg) eq_refl); exact F3|]. split; [rewrite (AF (4%bv : reg) eq_refl); exact F4|].
    intros x Hx. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity.
  Qed.

  Local Lemma agree_out2 : forall (M M' : word -> option byte) a n c k,
    (forall x : word, ~ (a <= bv_unsigned x < a + n) -> ~ (c <= bv_unsigned x < c + k) -> M' x = M x) ->
    agree_out [(a, n); (c, k)] M M'.
  Proof. intros M M' a n c k H x Hx. apply H; intros Hin; apply Hx; cbn [in_franges]; tauto. Qed.
  Local Lemma disj2 : forall a n c k b w, (b + w <= a \/ a + n <= b) -> (b + w <= c \/ c + k <= b) ->
    disj_franges [(a, n); (c, k)] b w.
  Proof. intros a n c k b w H1 H2 x Hx [Hin|[Hin|[]]]; lia. Qed.

  (* a frame / strm cell carried across out()'s ctx writes *)
  Local Ltac mv2 A H := apply (cell_agree_out _ _ _ _ _ _ _ A); [apply disj2; lia | lia | lia | exact H].

  (** left < wsize: out() of the window's written part, then the tail *)
  Lemma leave_full_out : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARSL v (b_w b) R ->
    getr R 26 = zw (ir_ret (w_r (b_w b))) ->
    getr R 18 = zw (if ir_ret (w_r (b_w b)) =? Z_STREAM_END then 1 else 0) ->
    0 <= ir_left (w_r (b_w b)) < is_wsize (w_s (b_w b)) -> is_wsize (w_s (b_w b)) <= bc_WN v ->
    0 <= ir_have (w_r (b_w b)) < 2 ^ 31 -> 0 <= I0 + ir_next (w_r (b_w b)) < 2 ^ 64 ->
    0 <= ZArmsGen.ibo_total (b_o b) <= DslZlib.IB_OUT_MAX -> 0 <= ZArmsGen.ibo_calls (b_o b) < 2 ^ 62 ->
    0 <= ZArmsGen.ibo_h (b_o b) < 2 ^ 64 ->
    (forall j, 0 <= j < bc_WN v -> 0 <= arr_get (is_window (w_s (b_w b))) j < 256) ->
    let b' := back_leave ZArmsGen.ib_out b in
    exists R' M', msteps s6u_segs (mkst R (zw pcb_leave) M s6u_rom) (mkst R' (getr (bc_R0 v) 1) M' s6u_rom)
      /\ getr R' 10 = zw (ir_ret (w_r (b_w b'))) /\ getr R' 2 = zw (bc_sp v) /\ ibsaved_ok R'
      /\ getr R' 3 = getr (bc_R0 v) 3 /\ getr R' 4 = getr (bc_R0 v) 4
      /\ cell s6u_segs M' (bc_CP v + 16) 8 (ZArmsGen.ibo_total (b_o b'))
      /\ cell s6u_segs M' (bc_CP v + 24) 8 (ZArmsGen.ibo_calls (b_o b'))
      /\ cell s6u_segs M' (bc_CP v + 32) 4 (ZArmsGen.ibo_stopped (b_o b'))
      /\ cell s6u_segs M' (bc_CP v + 40) 8 (ZArmsGen.ibo_h (b_o b'))
      /\ (forall x : word, ~ (bc_CP v + 16 <= bv_unsigned x < bc_CP v + 36) -> ~ (bc_CP v + 40 <= bv_unsigned x < bc_CP v + 48) ->
            ~ (bc_ZP v <= bv_unsigned x < bc_ZP v + 12) -> M' x = M x).
  Proof.
    intros b I0 R M HM HF HV H23 H18 Hl Hws Hh Hnx Hto Hca Hhh Hwin b'.
    destruct C as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW (NI1 & NI2 & NI3 & _) DNf DNZ DNS DNC DNW].
    clear DfS DfW DZS DZW DSC DSW DIf DIZ DIS DIC DIW OS OW DNf DNZ DNS DNC DNW.
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3).
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
    destruct HF as (F2 & F26 & F21 & F9 & F3 & F4). destruct HV as (V10 & V19).
    destruct Mfr as (Fsv & F136 & F80 & F88 & F72 & _).
    assert (AI : forall q : Z, 0 <= bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 q)) < 2 ^ 64)
      by (intros q; pose proof (bv_unsigned_in_range _ (getr (bc_R0 v) (Z_to_bv 5 q))) as X; unfold bv_modulus in X; exact X).
    unfold IB_FRAME in *.
    set (s := w_s (b_w b)) in *. set (r := w_r (b_w b)) in *. set (oc := b_o b) in *.
    set (n := is_wsize s - ir_left r).
    (* 1. up to out() *)
    destruct (leave_head_out M R (bc_sp v - 256) (bc_S v) (bc_W v) (bc_CP v) (ir_have r) (ir_left r) (is_wsize s)
                F2 F26 V19 V10 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3 ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) Hh Mws Mwin F80 F88)
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_1 & R1_8 & FR1).
    (* 2. out() *)
    assert (Hn : 0 < n <= bc_WN v /\ n < 2 ^ 31) by (unfold n; lia).
    assert (RET : ret_ok (zw (addr! (AddrU.f_inflateBack + 0x1188)))).
    { unfold ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. }
    assert (CWn : cells s6u_segs M (bc_W v) 1 1 n (arr_get (is_window s))) by (intros j Hj; apply Mwc; lia).
    pose proof (ib_out_run M R1 (bc_CP v) (bc_W v) n (is_window s) oc (zw (addr! (AddrU.f_inflateBack + 0x1188)))
                R1_10 R1_11 R1_12 R1_1 RET CC1 CC3 CC2 CW1 ltac:(lia) ltac:(lia)
                Hto Hca Hhh ltac:(intros j Hj; apply Hwin; lia)
                Ctot Ccal Cstp Chh CWn ltac:(intros x Hx; apply MmC; lia) ltac:(lia)) as IO.
    cbv zeta in IO.
    destruct IO as (R2 & M2 & MS2 & R2_10 & FR2 & Ct2 & Cc2 & Cs2 & Ch2 & G2 & O2).
    assert (A2 : agree_out [(bc_CP v + 16, 20); (bc_CP v + 40, 8)] M M2)
      by (apply agree_out2; intros x Hx1 Hx2; apply O2; lia).
    (* 3. the tail on M2 *)
    destruct (leave_tail M2 R2 (bc_sp v - 256) (bc_ZP v) (I0 + ir_next r) (ir_have r) (ir_ret r mod 2 ^ 64)
                (if ir_ret r =? Z_STREAM_END then 1 else 0)
                (if snd (ZArmsGen.ib_out oc (arr_slice (is_window s) 0 n)) then 1 else 0)
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 1))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 8)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 9))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 18)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 19))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 20)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 21))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 22)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 23))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 24)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 25))) (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 26)))
                (bv_unsigned (getr (bc_R0 v) (Z_to_bv 5 27)))
                ltac:(rewrite (FR2 2%bv), (FR1 2%bv) by reflexivity; exact F2) R2_10
                ltac:(rewrite (FR2 18%bv), (FR1 18%bv) by reflexivity; exact H18)
                ltac:(rewrite (FR2 26%bv), (FR1 26%bv) by reflexivity; rewrite zw_mod; exact H23)   (*                    ret is in s10 (x26) at 1.4 *)
                ltac:(rewrite (FR2 8%bv) by reflexivity; exact R1_8)
                ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CZ3 ltac:(lia)
                ltac:(destruct (snd (ZArmsGen.ib_out oc (arr_slice (is_window s) 0 n))); [right| left]; reflexivity)
                ltac:(destruct (ir_ret r =? Z_STREAM_END); [right| left]; reflexivity)
                ltac:(apply Z.mod_pos_bound; lia) Hh Hnx (AI 1) Cret
                (AI 8) (AI 9) (AI 18) (AI 19) (AI 20) (AI 21) (AI 22) (AI 23) (AI 24) (AI 25) (AI 26) (AI 27)
                ltac:(mv2 A2 Mnx) ltac:(mv2 A2 F72)
                ltac:(mv2 A2 (Fsv 1 248 ltac:(in_lit))) ltac:(mv2 A2 (Fsv 8 240 ltac:(in_lit)))
                ltac:(mv2 A2 (Fsv 9 232 ltac:(in_lit))) ltac:(mv2 A2 (Fsv 18 224 ltac:(in_lit)))
                ltac:(mv2 A2 (Fsv 19 216 ltac:(in_lit))) ltac:(mv2 A2 (Fsv 20 208 ltac:(in_lit)))
                ltac:(mv2 A2 (Fsv 21 200 ltac:(in_lit))) ltac:(mv2 A2 (Fsv 22 192 ltac:(in_lit)))
                ltac:(mv2 A2 (Fsv 23 184 ltac:(in_lit))) ltac:(mv2 A2 (Fsv 24 176 ltac:(in_lit)))
                ltac:(mv2 A2 (Fsv 25 168 ltac:(in_lit))) ltac:(mv2 A2 (Fsv 26 160 ltac:(in_lit)))
                ltac:(mv2 A2 (Fsv 27 152 ltac:(in_lit)))
                ltac:(intros x Hx; apply G2, MmZ; lia))
      as (R3 & MS3 & R3_10 & R3_2 & R3_1 & R3_8 & R3_9 & R3_18 & R3_19 & R3_20 & R3_21 & R3_22 & R3_23 & R3_24
          & R3_25 & R3_26 & R3_27 & FR3).
    (* 4. the posts *)
    exists R3, (wbytes (wbytes M2 (zw (bc_ZP v)) (Z_to_le_bytes 8 (I0 + ir_next r))) (zw (bc_ZP v + 8))
                       (Z_to_le_bytes 4 (ir_have r))).
    split; [rewrite zw_u in MS3; exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MS2 MS3))|].
    unfold b', back_leave. fold s r oc.
    rewrite (proj2 (Z.ltb_lt (ir_left r) (is_wsize s)) ltac:(lia)). change (is_wsize s - ir_left r) with n.
    destruct (ZArmsGen.ib_out oc (arr_slice (is_window s) 0 n)) as [o' stop] eqn:EO.
    try rewrite EO in R3_10. try rewrite EO in Ct2. try rewrite EO in Cc2. try rewrite EO in Cs2.
    try rewrite EO in Ch2. cbn [fst snd] in R3_10, Ct2, Cc2, Cs2, Ch2.
    cbn [b_w b_o w_r set_ret wset_r irset_ret ir_ret].
    split.
    { rewrite R3_10. unfold Z_BUF_ERROR, Z_STREAM_END.
      destruct stop; destruct (ir_ret r =? 1); cbn [Z.eqb andb Pos.eqb]; rewrite ?zw_mod; reflexivity. }
    split; [rewrite R3_2; f_equal; lia|].
    split.
    { intros q o Hin. cbn in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; rewrite ?zw_u in *; assumption|]); contradiction. }
    split; [rewrite (FR3 (3%bv : reg)), (FR2 (3%bv : reg)), (FR1 (3%bv : reg)) by reflexivity; exact F3|].
    split; [rewrite (FR3 (4%bv : reg)), (FR2 (4%bv : reg)), (FR1 (4%bv : reg)) by reflexivity; exact F4|].
    split; [apply cell_write_other; [apply cell_write_other; [exact Ct2| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
    split; [apply cell_write_other; [apply cell_write_other; [exact Cc2| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
    split; [apply cell_write_other; [apply cell_write_other; [exact Cs2| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
    split; [apply cell_write_other; [apply cell_write_other; [exact Ch2| ..]| ..]; rewrite ?length_Z_to_le_bytes; lia|].
    intros x Hx1 Hx2 Hx3. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia. apply O2; lia.
  Qed.
End Full.
End FXG.

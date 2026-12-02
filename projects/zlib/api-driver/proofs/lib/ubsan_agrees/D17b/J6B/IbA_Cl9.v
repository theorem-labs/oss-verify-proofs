(* E24b, IbA_Cl9 (       ): CODELENS over the walk's relation, the decode. The loop's relation (cle; at the head
   have < nlen + ndist), the relation once here is known (clc), and the decode against DECODE1 (cl_dec_rel): here
   with or without one byte, or in() with nothing to give (in() served before TABLE: IbInv's in()-exhausted fact) and
   inf_leave. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbIn6 IbA_Stored3 IbA_Cl1 IbA_ClM.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*                        (        speed list,            ;     ; proof-only, statements unchanged): drop the hypotheses lia
   cannot read before a lia / nia in a large context (        's `clear -` method, generic form) *)
Local Ltac clear_mem :=
  repeat match goal with
         | H : context [s6u_segs] |- _ => clear H
         | H : context [msteps] |- _ => clear H
         end.

Section ClRel.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** the state's counts and the code-length code's table pointer / bits in memory *)
  Definition clcells (s : inflate_state) (M : word -> option byte) : Prop :=
    cell s6u_segs M (bc_S v + 148) 4 (is_nlen s) /\ cell s6u_segs M (bc_S v + 152) 4 (is_ndist s)
    /\ cell s6u_segs M (bc_S v + 156) 4 (is_have s) /\ cell s6u_segs M (bc_S v + 120) 8 (bc_S v + 1384)
    /\ cell s6u_segs M (bc_S v + 136) 4 (is_lenbits s).

  (** the loop's relation at its head and at its end (a2 = nlen) *)
  Definition cle (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let w := b_w bx in let s := w_s w in let r := w_r w in
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS v w R
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c w)) (ir_next r + j) < 256)
    /\ getr R 12 = zw (is_nlen s) /\ clcells s M
    /\ bk_clinv s /\ is_mode s = TABLE /\ snd (ZArmsGen.ib_in (b_i bx)) = [] /\ zlength (snd (b_i bx)) < 2 ^ 31.

  (** here known (at 0x6d8): a2 = here, s9 = here >> 8, s2 = here.bits, s7 = bits *)
  Definition clc (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z) : Prop :=
    let w := b_w bx in let s := w_s w in let r := w_r w in
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS v w R
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c w)) (ir_next r + j) < 256)
    /\ clcells s M /\ bk_clinv s /\ is_mode s = TABLE /\ snd (ZArmsGen.ib_in (b_i bx)) = []
    /\ zlength (snd (b_i bx)) < 2 ^ 31 /\ is_have s < is_nlen s + is_ndist s
    /\ getr R 12 = zw here /\ getr R 27 = zw (here / 2 ^ 8) /\ getr R 18 = zw (code_bits here)
    /\ getr R 26 = zw (ir_bits r)
    /\ 0 <= here < 2 ^ 32 /\ 1 <= code_bits here <= 7 /\ code_bits here <= ir_bits r.

  (** the code-length code's entries: at most 7 bits, at least 1 *)
  Lemma cl_entry_bits : forall (s : inflate_state) (h : Z), bk_clinv s -> 0 <= h ->
    1 <= code_bits (code_at s (is_lencode s) (BITSv h (is_lenbits s))) <= is_lenbits s
    /\ is_lencode s = CDyn 0 /\ 1 <= is_lenbits s <= 7
    /\ code_at s (is_lencode s) (BITSv h (is_lenbits s)) = arr_get (is_codes s) (BITSv h (is_lenbits s))
    /\ 0 <= BITSv h (is_lenbits s) < 2 ^ is_lenbits s.
  Proof.
    intros s h I Hh. destruct I as (_ & _ & _ & Cok & _ & Hlb & _).
    unfold ctab_ok in Cok. destruct (ctab_ok_cases _ _ _ _ Cok) as (Elc & _ & T).
    pose proof (BITSv_bound h (is_lenbits s) ltac:(lia)) as Bi.
    destruct (tab_root_entry _ _ _ _ _ T Bi) as (Hcb & _).
    rewrite Elc. split; [exact Hcb|]. split; [reflexivity|]. split; [exact Hlb|]. split; [reflexivity | exact Bi].
  Qed.

  (** in() gives nothing at any call (return ra, whose failed-return path reaches 0x1194): inf_leave *)
  Lemma ib_null_post : forall (A : Type) (ra : Z) (bx : ibst) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', msteps s6u_segs (mkst R0 (zw ra) M0 s6u_rom)
                     (mkst R0' (zw (addr! (AddrU.f_inflateBack + 0x115c))) M0 s6u_rom) /\ (forall q, getr R0' q = getr R0 q)) ->
    IBMEM v bx I M -> IBFIX v R -> ir_have (w_r (b_w bx)) = 0 ->
    getr R 24 = zw (bc_W v + ir_put (w_r (b_w bx))) -> getr R 20 = zw (ir_left (w_r (b_w bx))) ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 144) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', msteps s6u_segs (mkst R (zw AddrU.f_ib_in) M s6u_rom) (mkst R' (zw pcb_leave) M' s6u_rom)
      /\ ib_arm_post v (BOut A (mkB (set_ret (null_in (b_w bx)) Z_BUF_ERROR) (b_i bx) (b_o bx))) M R' M' pcb_leave.
  Proof.
    intros A ra bx I R M RET RF HM HF H0 G27 G19 G10 G11 G1 Hn Hz.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I M) by (destruct bx; exact HM).
    destruct (ib_in_null_at v C ra bx (b_w bx) I R M RET RF HMw HF H0 G27 G19 G10 G11 G1 Hn Hz)
      as (R' & M' & MS & MF & HM' & HF' & HV' & G23 & G18).
    exists R', M'. split; [exact MS|]. unfold ib_arm_post. split; [exact MF|].
    split; [reflexivity|]. split; [exists 0; exact HM'|]. split; [exact HF'|]. split; [exact HV'|].
    split; [exact G23 | exact G18].
  Qed.

  (** the decode over the relation: here (a byte from next at most), or in() refusing and inf_leave *)
  Lemma cl_dec_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle bx I0 R M -> is_have (w_s (b_w bx)) < is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) ->
    match DECODE1 (is_lencode (w_s (b_w bx))) (is_lenbits (w_s (b_w bx))) (b_w bx) with
    | ARun here wd => exists R1 M1, msteps s6u_segs (mkst R (zw cl_H) M s6u_rom) (mkst R1 (zw cl_C) M1 s6u_rom)
        /\ ib_mframe v M M1 /\ clc (bset_w bx wd) I0 R1 M1 here
    | ALeave wl => exists R1 M1, msteps s6u_segs (mkst R (zw cl_H) M s6u_rom) (mkst R1 (zw pcb_leave) M1 s6u_rom)
        /\ ib_arm_post v (BOut bool (mkB (set_ret (null_in wl) Z_BUF_ERROR) (b_i bx) (b_o bx))) M R1 M1 pcb_leave
    | ARet _ _ => False
    end.
  Proof.
    intros bx I0 R M HE Hlt.
    destruct HE as (HM & HF & HV & Hb & Hh & Hin & G12 & (C132 & C136 & C140 & C104 & C120) & HI & Hm & Hn & Hz).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS CC _ _ DfS _ _ _ _ _ _ _ _ CI DIf _ _ _ _ _ _ OS _ NI DNf _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ _ Mfr MmF _ _ _ _ Marr].
    destruct Mfr as (_ & F136 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F112 & _).
    destruct Marr as (_ & _ & _ & _ & _ & Ccd & _ & _ & Bcd & _ & _).
    pose proof HF as (F2 & F26 & F21 & F9 & F3 & F4). pose proof HV as (V8 & V24 & V10 & V27 & V19).
    unfold IB_FRAME in *.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (destruct bx; exact HM).
    set (w := b_w bx) in *. set (s := w_s w) in *.
    set (hold := ir_hold (w_r w)) in *. set (bits := ir_bits (w_r w)) in *.
    destruct (cl_entry_bits s hold HI ltac:(lia)) as (Hcb & Elc & Hlb & Ecat & Bi).
    set (lb := is_lenbits s) in *.
    assert (H64 : 0 <= hold < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia).
    pose proof (Bcd (BITSv hold lb) ltac:(lia)) as Rc.
    unfold DECODE1. change 8%nat with (S 7).
    destruct (Z_le_gt_dec (code_bits (code_at s (is_lencode s) (BITSv hold lb))) bits) as [Hhit|Hmiss].
    - (* here at once *)
      rewrite (dec_hit 7 (is_lencode s) lb w Hhit). fold s hold. rewrite Ecat in Hhit, Hcb |- *.
      destruct (cl_dec_hit M R (bc_sp v - 256) (bc_S v) hold bits lb (arr_get (is_codes s)) F2 F26 V8 V24
                  ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) CS3 H64 Hb Hlb
                  F112 C120 C104 Ccd Bcd Hhit)
        as (R1 & MS & R1_12 & R1_25 & R1_18 & R1_23 & FR1).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      unfold clc. cbn [b_w bset_w b_i b_o].
      split; [exact HMw|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
      split; [exact Hb|]. split; [exact Hh|]. split; [exact Hin|].
      split; [unfold clcells; auto 6|]. split; [exact HI|]. split; [exact Hm|]. split; [exact Hn|].
      split; [exact Hz|]. split; [exact Hlt|].
      split; [exact R1_12|]. split; [exact R1_25|]. split; [exact R1_18|]. split; [exact R1_23|].
      split; [exact Rc|]. split; [lia | exact Hhit].
    - destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      + (* nothing unread: in() refuses *)
        rewrite (dec_leave 7 (is_lencode s) lb w ltac:(fold s hold bits; lia) H0). rewrite Ecat in Hmiss.
        rewrite H0 in V10.
        destruct (cl_dec_call M R (bc_sp v - 256) (bc_S v) (bc_CP v) hold bits lb (arr_get (is_codes s)) F2 F26 V8 V24
                    V10 F21 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) CS3
                    ltac:(lia) H64 Hb Hlb F112 C120 C104 Ccd Bcd F136 ltac:(lia))
          as (R1 & MS & R1_10 & R1_11 & R1_1 & R1_23 & FR1).
        assert (RET : ret_ok (zw cl_R)) by (unfold cl_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
        destruct (ib_null_post bool cl_R bx I0 R1 M RET cl_dec_ret_fail HM
                    ltac:(unfold IBFIX; rewrite !FR1 by reflexivity; exact HF) H0
                    ltac:(rewrite FR1 by reflexivity; exact V27) ltac:(rewrite FR1 by reflexivity; exact V19)
                    R1_10 ltac:(rewrite R1_11; f_equal; unfold IB_FRAME; lia) R1_1 Hn Hz)
          as (R' & M' & MS' & POST).
        exists R', M'. split; [exact (msteps_trans s6u_segs _ _ _ MS MS')|]. exact POST.
      + (* one byte off next, then here *)
        destruct Hv1 as [Hv1|Hv1]; [contradiction|].
        assert (Hh31 : ir_have (w_r w) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
        assert (Hnx : 1 <= I0 + ir_next (w_r w) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
        assert (HnF : I0 + ir_next (w_r w) + 1 <= bc_sp v - 256 \/ bc_sp v - 256 + 256 <= I0 + ir_next (w_r w))
          by (clear - Hv1 Hv0 H1 DIf DNf; lia).
        pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
        pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        set (byte := arr_get (ic_input (w_c w)) (ir_next (w_r w))) in *.
        assert (Hb6 : 0 <= bits <= 6) by lia.
        assert (Ph : ir_hold (w_r (pull1 w)) = hold + byte * 2 ^ bits) by (apply pull1_hold; fold hold bits byte; lia).
        assert (Pb : ir_bits (w_r (pull1 w)) = bits + 8)
          by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
        assert (Pv : ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1)
          by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
        pose proof (pull1_lt hold bits byte Hh ltac:(lia) Hby) as L8.
        destruct (cl_entry_bits s (hold + byte * 2 ^ bits) HI ltac:(clear - Hh Hby; apply Z.add_nonneg_nonneg; [lia | apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]]))
          as (Hcb' & _ & _ & Ecat' & Bi').   (*              0 <= hold + byte * 2 ^ bits by its parts (was nia, 2.5 s u) *)
        fold lb in Ecat', Hcb', Bi'. rewrite Ecat' in Hcb'.
        rewrite (dec_pull 6 (is_lencode s) lb w ltac:(fold s hold bits; lia) H1
                   ltac:(change (w_s w) with s; rewrite Ph, Pb, Ecat'; fold lb; lia)).
        rewrite Ph. change (w_s w) with s. rewrite Ecat'. rewrite Ecat in Hmiss.
        pose proof (Bcd (BITSv (hold + byte * 2 ^ bits) lb) ltac:(lia)) as Rc'.
        destruct (cl_dec_pull M R (bc_sp v - 256) (bc_S v) hold bits (ir_have (w_r w)) (I0 + ir_next (w_r w)) byte lb
                    (arr_get (is_codes s)) F2 F26 V8 V24 V10 F9 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                    ltac:(lia) ltac:(lia) CS3 Hh Hb6 Hlb ltac:(lia) Hnx Hby ltac:(clear - DfS; lia) HnF
                    F112 C120 C104 Ccd Bcd Mnx Cby ltac:(intros x Hx; apply MmF; lia) ltac:(lia) ltac:(lia))
          as (R1 & MS & R1_8 & R1_24 & R1_10 & R1_12 & R1_25 & R1_18 & R1_23 & FR1).
        pose proof (ibmem_pull1 v C bx I0 M HM ltac:(fold w; lia)) as HM1. unfold IB_FRAME in HM1.
        exists R1. eexists. split; [exact MS|].
        split; [apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
        unfold clc. cbn [b_w bset_w b_i b_o]. rewrite Pb.
        split; [exact HM1|]. split; [unfold IBFIX; rewrite !FR1 by reflexivity; exact HF|].
        split.
        { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R1_8|]. split; [exact R1_24|].
          split; [exact R1_10|]. rewrite !FR1 by reflexivity. split; [exact V27 | exact V19]. }
        split; [lia|]. split; [rewrite Ph; lia|].
        split.
        { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
          replace (ir_next (w_r w) + 1 + j) with (ir_next (w_r w) + (1 + j)) by lia. apply Hin. lia. }
        split.
        { unfold clcells. change (w_s (pull1 w)) with s.
          split; [apply cell_write_other; [exact C132 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
          split; [apply cell_write_other; [exact C136 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
          split; [apply cell_write_other; [exact C140 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
          split; [apply cell_write_other; [exact C104 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
          apply cell_write_other; [exact C120 | ..]; rewrite ?length_Z_to_le_bytes; lia. }
        split; [exact HI|]. split; [exact Hm|]. split; [exact Hn|]. split; [exact Hz|]. split; [exact Hlt|].
        split; [exact R1_12|]. split; [exact R1_25|]. split; [exact R1_18|]. split; [exact R1_23|].
        split; [exact Rc'|]. split; [lia | lia].
  Qed.
End ClRel.

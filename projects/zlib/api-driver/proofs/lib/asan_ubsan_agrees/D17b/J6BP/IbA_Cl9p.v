(* ZIB_P, IbA_Cl9p (mmap-port): the P twin of             (       ): CODELENS over the walk's relation, the decode, on
   IbA_Cl1p's walks. The loop's relation (cle; at the head +0x618 and at the end +0x560: s8 = 24, s9 = in()'s
   descriptor, strm spilled at FR + 0, a2 = nlen), the relation once here is known (clc, at +0x6b0: a2 = the entry's
   address, s8 = here.bits, so only IBFIXL), and the decode against DECODE1 (cl_dec_rel): here with or without one
   byte, or in() with nothing to give (in() served before TABLE: IbInv's in()-exhausted fact) and inf_leave.
   Written on J6BP r2 (IBFIXL in ib_arm_post's BOut and in IbIn6p). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase
  InflateInv InflateInvTab InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbLib6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbPull6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbMem6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbIn6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_Tab5p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_Cl0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_Cl1p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_ClMp.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section ClRel.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (** the state's counts and the code-length code's table pointer / bits in memory *)
  Definition clcells (s : inflate_state) (M : word -> option byte) : Prop :=
    cell DPImg.psegs M (bc_S v + 148) 4 (is_nlen s) /\ cell DPImg.psegs M (bc_S v + 152) 4 (is_ndist s)
    /\ cell DPImg.psegs M (bc_S v + 156) 4 (is_have s) /\ cell DPImg.psegs M (bc_S v + 120) 8 (bc_S v + 1384)
    /\ cell DPImg.psegs M (bc_S v + 136) 4 (is_lenbits s).

  (* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0x500 .. + 0x8a0): the
     loop keeps s0 = state + 160 (inflate_table's &next argument; reloaded from 72(sp) after every PULL) where
     1.3.1 kept in()'s descriptor in s9 (at 1.4 the descriptor is loaded from 120(sp) at each call), and the
     entry spills s1 = out to 16(sp) (1.3.1: strm to 0(sp)): the fourth part of cle / clc is `x8 = S + 160`, the
     fifth the spill cell FR + 16 = out; here.bits is s9 (x25); put / left are x26 / x20 *)
  (** the loop's relation at its head and at its end (a2 = nlen; out spilled at FR + 16 by the entry) *)
  Definition cle (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let w := b_w bx in let s := w_s w in let r := w_r w in
    IBMEM v bx I0 M /\ IBFIX v R /\ IBVARS v w R /\ getr R 8 = zw (bc_S v + 160)
    /\ cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c w)) (ir_next r + j) < 256)
    /\ getr R 12 = zw (is_nlen s) /\ clcells s M
    /\ bk_clinv s /\ is_mode s = TABLE /\ snd (ZArmsGen.ib_in (b_i bx)) = [] /\ zlength (snd (b_i bx)) < 2 ^ 31.

  (** here known (at +0x620): a2 = the entry's address, s9 = here.bits *)
  Definition clc (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z) : Prop :=
    let w := b_w bx in let s := w_s w in let r := w_r w in
    IBMEM v bx I0 M /\ IBFIXL v R /\ IBVARS v w R /\ getr R 8 = zw (bc_S v + 160)
    /\ cell DPImg.psegs M (bc_sp v - IB_FRAME + 16) 8 AddrP.f_ib_out
    /\ 0 <= ir_bits r < 64 /\ 0 <= ir_hold r < 2 ^ ir_bits r
    /\ (forall j, 0 <= j < ir_have r -> 0 <= arr_get (ic_input (w_c w)) (ir_next r + j) < 256)
    /\ clcells s M /\ bk_clinv s /\ is_mode s = TABLE /\ snd (ZArmsGen.ib_in (b_i bx)) = []
    /\ zlength (snd (b_i bx)) < 2 ^ 31 /\ is_have s < is_nlen s + is_ndist s
    /\ (exists A, getr R 12 = zw A /\ 0 < A /\ A + 4 < 2 ^ 63 /\ cell DPImg.psegs M A 4 here)
    /\ getr R 25 = zw (code_bits here)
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

  (** in() gives nothing at a call whose failed return reaches in_fail (+0xf08, strm kept in s1): inf_leave *)
  Lemma ib_null_post : forall (A : Type) (ra : Z) (bx : ibst) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', msteps DPImg.psegs (mkst R0 (zw ra) M0 s6p_rom)
                     (mkst R0' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M0 s6p_rom)
                   /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)) ->
    IBMEM v bx I M -> IBFIXL v R -> ir_have (w_r (b_w bx)) = 0 ->
    getr R 26 = zw (bc_W v + ir_put (w_r (b_w bx))) -> getr R 20 = zw (ir_left (w_r (b_w bx))) ->
    getr R 10 = zw (bc_CP v) -> getr R 11 = zw (bc_sp v - IB_FRAME + 128) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', msteps DPImg.psegs (mkst R (zw AddrP.f_ib_in) M s6p_rom) (mkst R' (zw pcb_leave) M' s6p_rom)
      /\ ib_arm_post v (BOut A (mkB (set_ret (null_in (b_w bx)) Z_BUF_ERROR) (b_i bx) (b_o bx))) M R' M' pcb_leave.
  Proof.
    intros A ra bx I R M RET RF HM HF H0 G27 G19 G10 G11 G1 Hn Hz.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I M) by (destruct bx; exact HM).
    destruct (ib_in_null_at v C ra bx (b_w bx) I R M RET RF HMw HF H0 G27 G19 G10 G11 G1 Hn Hz)
      as (R' & M' & MS & MF & HM' & HF' & HV' & G25 & G8).
    exists R', M'. split; [exact MS|]. unfold ib_arm_post. split; [exact MF|].
    split; [reflexivity|]. split; [exists 0; exact HM'|]. split; [exact HF'|]. split; [exact HV'|].
    split; [exact G25 | exact G8].
  Qed.

  (** the decode over the relation: here (a byte from next at most), or in() refusing and inf_leave *)
  Lemma cl_dec_rel : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle bx I0 R M -> is_have (w_s (b_w bx)) < is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) ->
    match DECODE1 (is_lencode (w_s (b_w bx))) (is_lenbits (w_s (b_w bx))) (b_w bx) with
    | ARun here wd => exists R1 M1, msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom) (mkst R1 (zw cl_C) M1 s6p_rom)
        /\ ib_mframe v M M1 /\ clc (bset_w bx wd) I0 R1 M1 here
    | ALeave wl => exists R1 M1, msteps DPImg.psegs (mkst R (zw cl_H) M s6p_rom) (mkst R1 (zw pcb_leave) M1 s6p_rom)
        /\ ib_arm_post v (BOut bool (mkB (set_ret (null_in wl) Z_BUF_ERROR) (b_i bx) (b_o bx))) M R1 M1 pcb_leave
    | ARet _ _ => False
    end.
  Proof.
    intros bx I0 R M HE Hlt.
    destruct HE as (HM & HF & HV & G25 & C0 & Hb & Hh & Hin & G12 & (C132 & C136 & C140 & C104 & C120) & HI & Hm & Hn & Hz).
    pose proof C as C'.
    destruct C' as [_ Csp _ CS CC _ _ DfS _ _ _ _ _ _ _ _ CI DIf _ _ _ _ _ _ OS _ NI DNf _ _ _ _ Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    pose proof HM as HM'.
    destruct HM' as [_ _ _ _ _ _ _ Min Mnx (Hv0 & Hv1) _ _ _ _ Mfr MmF _ _ _ _ Marr].
    destruct Mfr as (_ & F120 & _ & _ & _ & _ & _ & _ & _ & F72 & _).
    destruct Marr as (_ & _ & _ & _ & _ & Ccd & _ & _ & Bcd & _ & _).
    pose proof HF as (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). pose proof HV as (V18 & V21 & V20 & V27 & V19).
    pose proof (IBFIX_L v R HF) as HFL.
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
      destruct (cl_dec_hit M R (bc_S v) hold bits lb (arr_get (is_codes s)) F26 V18 V21 ltac:(lia) ltac:(lia) CS3
                  H64 Hb Hlb C120 C104 Ccd Hhit)
        as (R1 & MS & R1_12 & R1_24 & R1_10 & R1_11 & FR1).
      exists R1, M. split; [exact MS|]. split; [apply ib_mframe_refl|].
      unfold clc. cbn [b_w bset_w b_i b_o].
      split; [exact HMw|]. split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HFL|].
      split; [unfold IBVARS; cbv zeta; rewrite !FR1 by reflexivity; exact HV|].
      split; [rewrite FR1 by reflexivity; exact G25|]. split; [exact C0|].
      split; [exact Hb|]. split; [exact Hh|]. split; [exact Hin|].
      split; [unfold clcells; auto 6|]. split; [exact HI|]. split; [exact Hm|]. split; [exact Hn|].
      split; [exact Hz|]. split; [exact Hlt|].
      split; [exists (bc_S v + 1384 + 4 * BITSv hold lb); split; [exact R1_12|]; split; [lia|]; split; [lia|];
              exact (Ccd (BITSv hold lb) ltac:(lia))|].
      split; [exact R1_24|]. split; [exact Rc|]. split; [lia | exact Hhit].
    - destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      + (* nothing unread: in() refuses *)
        rewrite (dec_leave 7 (is_lencode s) lb w ltac:(fold s hold bits; lia) H0). rewrite Ecat in Hmiss.
        rewrite H0 in V20.
        destruct (cl_dec_call M R (bc_sp v - 240) (bc_S v) (bc_CP v) hold bits lb (arr_get (is_codes s)) F2 F26 V18 V21
                    V20 F22 F120 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(lia) CS3
                    ltac:(lia) H64 Hb Hlb C120 C104 Ccd ltac:(lia))
          as (R1 & MS & R1_10 & R1_11 & R1_1 & R1_8 & FR1).
        assert (RET : ret_ok (zw cl_R)) by (unfold cl_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
        destruct (ib_null_post bool cl_R bx I0 R1 M RET
                    ltac:(intros M0 R0 H; destruct (cl_dec_ret_fail M0 R0 H) as (R0' & MS0 & F0);
                          exists R0'; split; [exact MS0 | intros q _; apply F0])
                    HM ltac:(unfold IBFIXL; rewrite !FR1 by reflexivity; exact HFL) H0
                    ltac:(rewrite FR1 by reflexivity; exact V27) ltac:(rewrite FR1 by reflexivity; exact V19)
                    R1_10 ltac:(rewrite R1_11; f_equal; unfold IB_FRAME; lia) R1_1 Hn Hz)
          as (R' & M' & MS' & POST).
        exists R', M'. split; [exact (msteps_trans DPImg.psegs _ _ _ MS MS')|]. exact POST.
      + (* one byte off next, then here *)
        destruct Hv1 as [Hv1|Hv1]; [contradiction|].
        assert (Hh31 : ir_have (w_r w) < 2 ^ 31) by (clear - Hv1 CI3 NI3; lia).
        assert (Hnx : 1 <= I0 + ir_next (w_r w) < 2 ^ 63 - 1) by (clear - Hv1 Hv0 H1 NI1 NI2 NI4 CI1 CI2; lia).
        assert (HnF : I0 + ir_next (w_r w) + 1 <= bc_sp v - 240 + 72 \/ bc_sp v - 240 + 136 <= I0 + ir_next (w_r w))
          by (clear - Hv1 Hv0 H1 DIf DNf; lia).
        pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
        pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        set (byte := arr_get (ic_input (w_c w)) (ir_next (w_r w))) in *.
        assert (Hb6 : 0 <= bits <= 6) by lia.
        assert (Ph : ir_hold (w_r (pull1 w)) = hold + byte * 2 ^ bits) by (apply tab_pull1_hold; fold hold bits byte; lia).
        assert (Pb : ir_bits (w_r (pull1 w)) = bits + 8)
          by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
        assert (Pv : ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1)
          by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
        pose proof (pull1_lt hold bits byte Hh ltac:(lia) Hby) as L8.
        destruct (cl_entry_bits s (hold + byte * 2 ^ bits) HI ltac:(nia)) as (Hcb' & _ & _ & Ecat' & Bi').
        fold lb in Ecat', Hcb', Bi'. rewrite Ecat' in Hcb'.
        rewrite (dec_pull 6 (is_lencode s) lb w ltac:(fold s hold bits; lia) H1
                   ltac:(change (w_s w) with s; rewrite Ph, Pb, Ecat'; fold lb; lia)).
        rewrite Ph. change (w_s w) with s. rewrite Ecat'. rewrite Ecat in Hmiss.
        pose proof (Bcd (BITSv (hold + byte * 2 ^ bits) lb) ltac:(lia)) as Rc'.
        destruct (cl_dec_pull M R (bc_sp v - 240) (bc_S v) hold bits (ir_have (w_r w)) (I0 + ir_next (w_r w)) byte lb
                    (arr_get (is_codes s)) F2 F26 V18 V21 V20 ltac:(lia) ltac:(rewrite Zminus_mod, Csp3; reflexivity)
                    ltac:(lia) ltac:(lia) CS3 Hh Hb6 Hlb ltac:(lia) Hnx Hby ltac:(clear - Sb; lia) HnF
                    C120 C104 Ccd Mnx Cby F72 ltac:(intros x Hx; apply MmF; lia) ltac:(lia) ltac:(lia))
          as (R1 & MS & R1_18 & R1_21 & R1_20 & R1_12 & R1_24 & R1_10 & R1_11 & R1_8 & FR1).
        pose proof (ibmem_pull1 v C bx I0 M HM ltac:(fold w; lia)) as HM1. unfold IB_FRAME in HM1.
        exists R1. eexists. split; [exact MS|].
        split; [apply ib_mframe_w; unfold IB_FRAME; rewrite ?length_Z_to_le_bytes; lia|].
        unfold clc. cbn [b_w bset_w b_i b_o]. rewrite Pb.
        assert (Wo : forall a n x, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                       (a + Z.of_nat n <= bc_sp v - 240 + 128 \/ bc_sp v - 240 + 136 <= a) ->
                       cell DPImg.psegs M a n x ->
                       cell DPImg.psegs (wbytes M (zw (bc_sp v - 240 + 128)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w) + 1))) a n x).
        { intros a n x Ha0 Ha1 Ha Cx. apply cell_write_other; [exact Cx | ..]; rewrite ?length_Z_to_le_bytes; lia. }
        split; [exact HM1|]. split; [unfold IBFIXL; rewrite !FR1 by reflexivity; exact HFL|].
        split.
        { unfold IBVARS. cbv zeta. rewrite Ph, Pb, Pv. split; [exact R1_18|]. split; [exact R1_21|].
          split; [exact R1_20|]. rewrite !FR1 by reflexivity. split; [exact V27 | exact V19]. }
        split; [exact R1_8|].
        split; [unfold IB_FRAME; apply Wo; [lia | cbn; lia | cbn; lia |exact C0]|].
        split; [lia|]. split; [rewrite Ph; lia|].
        split.
        { intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
          replace (ir_next (w_r w) + 1 + j) with (ir_next (w_r w) + (1 + j)) by lia. apply Hin. lia. }
        split.
        { unfold clcells. change (w_s (pull1 w)) with s.
          split; [apply Wo; [lia | cbn; lia | cbn; lia |exact C132]|]. split; [apply Wo; [lia | cbn; lia | cbn; lia |exact C136]|].
          split; [apply Wo; [lia | cbn; lia | cbn; lia |exact C140]|]. split; [apply Wo; [lia | cbn; lia | cbn; lia |exact C104]|].
          apply Wo; [lia | cbn; lia | cbn; lia |exact C120]. }
        split; [exact HI|]. split; [exact Hm|]. split; [exact Hn|]. split; [exact Hz|]. split; [exact Hlt|].
        split; [exists (bc_S v + 1384 + 4 * BITSv (hold + byte * 2 ^ bits) lb); split; [exact R1_12|];
                split; [lia|]; split; [lia|]; apply Wo; [lia | cbn; lia | cbn; lia |exact (Ccd (BITSv (hold + byte * 2 ^ bits) lb) ltac:(lia))]|].
        split; [exact R1_24|]. split; [exact Rc'|]. split; [lia | lia].
  Qed.
End ClRel.

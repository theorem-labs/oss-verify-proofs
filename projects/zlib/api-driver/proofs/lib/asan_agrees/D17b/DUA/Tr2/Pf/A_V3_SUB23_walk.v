(*                           (   ,                  ; api r2          ASAN, pin             (sha256          of the stripped
   twin), lps         ): the MACHINE WALKS of the ASan VM check arms 3 (expect last) and 4 (expect live), the r2 twins of
   the 11-15 walks of         D17b/DUA/Sp (replay 0), same names and statement form: A_tr_V1A.A_tr_VL (l.118-212),
   A_tr_V2A.live_inc_eqA (l.79-90), A_tr_VLVloop (l.648-700), A_tr_VLV (l.707-831), over r2 A_tr_J.lregs0 (              
   V in s10, s9 = V + 576, s11 = V + 192, the shadow base in s6, s5 = 1). IMPORTED, never restated (   ): the compare sites'
   labels A_TR_VCMP2 / A_TR_VCMP3 (my D17b/DUA/Tr2/Pf/A_tr_VCMP), the VM frame's labels A_TR_VS0 / A_TR_VUJ / vop_targetA
   (             's D17b/DUA/Tr2/Pf/A_S06_VOP_wH), liveA_hit / liveA_count / liveA_count_range (             's
   D17b/DUA/Tr2/Pf/A_Vchk_lib), shz_rd (             's D17b/DUA/Tr2/A_u16). Symbol plus offset only.
   r2 code read (my                    ; strings by                 , checked by the build):
   - last, vop_targetA 3 = target_run+0x2a1c: bne fe,pc; short: s4 := 1, a1 = .str.12, j A_TR_VS0 (+0x2ab4). Else +0x2e84
     bltu pc,fe (taken); +0x2e8c s4 := 1, a4 = pc + 1, a0 = prog + pc, V.pc := pc + 1, the shadow byte of a0 (srl / add s6
     / lb / beqz; its stub +0x5e28 and report call +0x6784 not taken: the byte is 0), want := lbu; want >= 4 -> a1 = .str.13,
     a0 = V, a2 = want, jal dsl_vnote at +0x4bdc (ra A_TR_VUJ = +0x4be0, which jumps to the fail tail); else +0x43b4 s4 := 1,
     s3 := V.last_rc, a4 = .str.7 / .str.8, +0x48f4 a1 = .str.14, a0 = V, a2 = want, a3 = got, jal dsl_vnote at +0x4908
     (ra A_TR_VCMP2 = +0x490c).
   - live, vop_targetA 4 = target_run+0x2a30: a0 = fe - pc; bltu s5 (= 1),a0; short: s4 := 1, a1 = .str.15, j +0x2ab4.
     Else +0x2ed4 bltu pc,fe (taken); kind := prog[pc] after its shadow byte (stub +0x5e34, report +0x6788), V.pc := pc + 1;
     +0x43d0 reload pc, bgeu pc,fe (not taken), want := prog[pc + 1] after its shadow byte (stub +0x5e80, report +0x67a4),
     V.pc := pc + 2, s4 := 1; kind > 64 -> a1 = .str.16, a0 = V, jal dsl_vnote at +0x4bdc (ra A_TR_VUJ); else s3 := 0,
     a0 := s11, the count loop A_TR_VLVL = +0x4428 .. +0x444c (no shadow checks: V lies in target_run's own fake frame),
     A_TR_VLVX = +0x4450 beq s2,s3: a5 = .str.7 / .str.8, a1 = .str.17, the note block +0x4ba8 (shared with the count arm):
     a0 = V, a3 = want, a4 = got, jal dsl_vnote (ra A_TR_VCMP3 = +0x4bb8).
   What differs from 11-15: the offsets; V in s10, the shadow base in s6; the loop's pointer from s11 (11-15: the frame slot
   S1 + 536, so A_tr_VLV drops 11-15's premises on S1 + 536, rng RNG S1 672, V + VSIZE <= S1, S1 + 704 <= 2^47) and its
   end in s9; `li s4,1` on each line's way (the fail tail stores s4 as V.failed), so every continuation has s4 = 1.
   Proofs of the arms (C_lastA / C_liveA's r2 twins) wait on the ASan proof library (   ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16 ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH A_Vchk_lib A_tr_VCMP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the live arm's own cut points (11-15 A_tr_V2A.A_TR_VLVL / A_TR_VLVX) *)
Definition A_TR_VLVL : Z := AddrA.f_target_run + 0x4428.   (** the live count loop's head *)
Definition A_TR_VLVX : Z := AddrA.f_target_run + 0x4450.   (** after the loop: beq want,got *)

(** the loop body's bit arithmetic: and (hk != 0) (or (kind == 0) (hk == kind)) on 0/1 values (11-15 A_tr_V2A.v l.79) *)
Lemma live_inc_eqA : forall kind hk, 0 <= kind -> 0 <= hk ->
  Z.land (Z.b2z (0 <? hk)) (Z.lor (Z.b2z (kind <? 1)) (Z.b2z (Z.lxor hk kind <? 1))) = (if liveA_hit kind (hk, 0, 0) then 1 else 0).
Proof.
  intros kind hk Hk Hh. unfold liveA_hit.
  assert (X : (Z.lxor hk kind <? 1) = (hk =? kind)).
  { destruct (Z.eqb_spec hk kind) as [->|NE].
    - rewrite Z.lxor_nilpotent. reflexivity.
    - apply Z.ltb_ge. pose proof (Z.lxor_nonneg hk kind). assert (Z.lxor hk kind <> 0) by (intros E; apply Z.lxor_eq in E; lia). lia. }
  rewrite X.
  destruct (Z.ltb_spec 0 hk); destruct (Z.ltb_spec kind 1); destruct (Z.eqb_spec hk kind); destruct (Z.eqb_spec hk 0);
    destruct (Z.eqb_spec kind 0); subst; cbn; try reflexivity; lia.
Qed.

Section TrV3A.
  Context {rc : runConstT}.

  (** the last-rc arm (a1 = prog, a3 = fe, a4 = pc - 1, a5 = pc) *)
  Lemma A_tr_VL : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> u8ro psegs m (mv_prog v) payload ->
    Z.of_nat (length payload) = mv_prog_len v -> mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    0 <= mv_prog v -> mv_prog v + mv_prog_len v <= 2^47 -> (mv_prog v + mv_prog_len v <= V \/ V + VSIZE <= mv_prog v) ->
    shz0 psegs m (mv_prog v) (mv_prog_len v) -> amem_rng V VSIZE -> 0 <= mv_last_rc v <= 3 ->
    rng RNG V VSIZE -> rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    let want := zbyte_at payload (mv_pc v) in
    (* short *)
    (forall y10 : word, mv_frame_end v = mv_pc v ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 y10 (Z_to_bv 64 AddrA.d_dsl____str__12)
                                     x12 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v))
                                     x16 x17 x18 x19 (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_VS0) fc None m (seg_rom psegs))) ->
    (* want unknown *)
    (forall (m' : word -> option byte), mv_pc v < mv_frame_end v -> 3 < want ->
       VAT psegs m' V (set_pc v (mv_pc v + 1)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_VUJ) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d_dsl____str__13) (Z_to_bv 64 want) (Z_to_bv 64 (mv_frame_end v))
                                     (Z_to_bv 64 (mv_pc v + 1)) (Z_to_bv 64 (mv_pc v)) x16 x17 (Z_to_bv 64 want) x19
                                     (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    (* the want/got line *)
    (forall (m' : word -> option byte), mv_pc v < mv_frame_end v -> want <= 3 ->
       VAT psegs m' V (set_pc v (mv_pc v + 1)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_VCMP2) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d_dsl____str__14) (Z_to_bv 64 want) (Z_to_bv 64 (mv_last_rc v))
                                     (Z_to_bv 64 (if want =? mv_last_rc v then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8))
                                     (Z_to_bv 64 (mv_pc v)) x16 x17 (Z_to_bv 64 want) (Z_to_bv 64 (mv_last_rc v))
                                     (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 (Z_to_bv 64 (mv_prog v)) x12
                                  (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v))
                                  x16 x17 x18 x19 x20 x28 x29 x30 x31) F (Z_to_bv 64 (vop_targetA 3)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF MI PB PL LE FEL P0 PPB SEP SZP VAM LRC RV RP FPS RI want KS KU KN.
    unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    unfold vop_targetA, A_V_stmts.A_V_ENTRY, A_V_stmts.A_V_LAST. cbn [Z.eqb Pos.eqb]. cbv iota.
    vat_open V0.
    (* bne fe,pc *)
    zstep.
    destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [EQ|NE].
    - (* short: li s4,1 ; auipc ; a1 = .str.12 ; j A_TR_VS0 *)
      brF_f Br. clear Br. zstep. zstep. zstep. zstep. unfold A_TR_VS0 in KS. exact (KS _ EQ).
    - brF_t Br. clear Br.
      assert (LT : mv_pc v < mv_frame_end v) by lia.
      pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
      pose proof SZP as SZPr. unfold shz0, shadow_of, SHB in SZPr.
      pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
      set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
      assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
      { unfold NP, nshz. rewrite Z2Nat.id; [lia|]. pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
      pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M1.
      pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2.
      assert (HNP : Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP) by (rewrite repeat_length; reflexivity).
      assert (NPv : Z.of_nat NP = Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 + 1).
      { unfold NP, nshz. rewrite Z2Nat.id; [reflexivity|].
        pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
      assert (SDJ : Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= V
                    \/ V + 648 <= Z.shiftr (mv_prog v) 3 + 2147450880).
      { rewrite NPv. clear - VAM P0 PPB PL FEL LT R1 R4. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VAM. Z.div_mod_to_equations. lia. }
      (* +0x2e84 bltu pc,fe (taken) ; li s4,1 ; a4 = pc + 1 ; a0 = prog + pc ; sd pc ; srl ; add s6 *)
      zstep. brF_t Br. clear Br.
      zstep. zstep. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) by lia.
      zstep. zstep. zstep. zstep.
      unfold SHB.
      shz_rd SZPr (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
      (* lb ; beqz (taken: the report stub +0x5e28 is not reached) *)
      zstep. zstep. first [if_true| if_false].
      (* lbu want ; li a0,4 ; bgeu want,4 *)
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RB.
      pose proof (zbyte_at_range payload (mv_pc v)) as BR.
      zstep. zstep. zstep. rewrite <- ZB. fold want. fold want in BR.
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V1 : VAT psegs mx V (set_pc v (mv_pc v + 1))) by (vat_close; eassumption) end.
      destruct (Z.le_gt_cases want 3) as [W3|W4].
      + brF_f Br. clear Br.
        (* j +0x43b4 ; li s4,1 ; lw s3 = last_rc ; beq want,last_rc *)
        zstep. zstep. zstep. rewrite (sx32_small (mv_last_rc v)) by lia. zstep.
        destruct (Z.eqb_spec want (mv_last_rc v)) as [E|N].
        * (* +0x48ec a4 = .str.7 ; +0x48f4 a1 = .str.14 ; a0 = V ; a2 = want ; a3 = got ; jal dsl_vnote *)
          brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          unfold A_TR_VCMP2 in KN. eapply KN; [exact LT| exact W3| exact V1| eassumption| eassumption| eassumption].
        * (* +0x43c0 a4 = .str.8 ; j +0x48f4 ; a1 = .str.14 ; a0 = V ; a2 = want ; a3 = got ; jal dsl_vnote *)
          brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          unfold A_TR_VCMP2 in KN. eapply KN; [exact LT| exact W3| exact V1| eassumption| eassumption| eassumption].
      + (* +0x2ec0 a1 = .str.13 ; a0 = V ; a2 = want ; j +0x4bdc ; jal dsl_vnote (ra A_TR_VUJ) *)
        brF_t Br. clear Br.
        zstep. zstep. zstep. zstep. zstep. zstep.
        unfold A_TR_VUJ in KU. eapply KU; [exact LT| exact W4| exact V1| eassumption| eassumption| eassumption].
  Qed.

  (** the live count loop from a slot (|post| slots to go): a0 = &h[16 - |post|], s3 = acc, s9 = &h[16]; at the exit
      s3 = acc + the count of the rest *)
  Lemma A_tr_VLVloop : forall (post : list (Z * Z * Z)) (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB kind acc hA : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= kind <= 64 -> (1 <= length post <= 16)%nat -> 0 <= acc ->
    acc + Z.of_nat (length post) <= 16 ->
    Forall h_wf post -> Forall (fun e => 0 <= fst (fst e)) post ->
    hA + 24 * Z.of_nat (length post) = V + 576 ->
    rw_cells psegs m hA (hcells post) -> mem_inv psegs m ->
    rng RNG V VSIZE -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall (y10 y11 y13 y14 : word),
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 y10 y11 (Z_to_bv 64 kind) y13 y14 x15 x16 x17
                                     x18 (Z_to_bv 64 (acc + liveA_count kind post)) x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_VLVX) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 hA)
                                  x11 (Z_to_bv 64 kind) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 acc) x20 x28 x29 x30 x31)
                           F (Z_to_bv 64 A_TR_VLVL) fc None m (seg_rom psegs)).
  Proof.
    induction post as [|[[hk p] n] post IH]; intros until x31; intros VI VB KR LEN A0 A16 HWF HNN EhA VH MI RV RI K;
      [cbn in LEN; lia|].
    unfold lregs0 in *. unfold VSIZE in *.
    cbn [length] in LEN, A16, EhA, VH |- *.
    pose proof (Forall_inv HWF) as EWF. cbn in EWF. unfold zi31, zu64 in EWF. pose proof (Forall_inv HNN) as NN. cbn in NN.
    pose proof (Forall_inv_tail HWF) as HWF'. pose proof (Forall_inv_tail HNN) as HNN'.
    assert (EhA' : hA + 24 + 24 * Z.of_nat (length post) = V + 576) by lia.
    change (hcells ((hk, p, n) :: post)) with (hcells ([] ++ (hk, p, n) :: post)) in VH.
    apply (proj1 (hcells_split3 psegs m hA [] (hk, p, n) post)) in VH. destruct VH as (_ & VE & VH').
    cbn [length] in VE, VH'.
    replace (hA + 24 * Z.of_nat 0) with hA in VE by lia. replace (hA + 24 * Z.of_nat 0 + 24) with (hA + 24) in VH' by lia.
    unfold hcell in VE.
    unfold A_TR_VLVL.
    (* lw hk ; seqz ; snez ; xor ; seqz ; or ; and ; add a0,24 ; addw s3 ; bne a0,s9 *)
    zstep. rewrite (sx32_small hk) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite live_inc_eqA by lia.
    pose proof (liveA_count_range kind post) as LCR.
    set (inc := if liveA_hit kind (hk, 0, 0) then 1 else 0) in *.
    assert (IR : 0 <= inc <= 1) by (subst inc; destruct (liveA_hit kind (hk, 0, 0)); lia).
    rewrite (swrap32_id (acc + inc)) by lia || idtac.
    zstep.
    destruct post as [|e post'].
    - (* the last slot: fall through to the exit *)
      cbn [length Z.of_nat] in *. assert (hA + 24 = V + 576) by lia.
      brF_f Br. clear Br.
      cbn [liveA_count] in K. change (liveA_hit kind (hk, p, n)) with (liveA_hit kind (hk, 0, 0)) in K. fold inc in K.
      replace (acc + (inc + 0)) with (acc + inc) in K by lia. apply K.
    - cbn [length] in LEN, A16, EhA, EhA'. brF_t Br. clear Br.
      cbn [liveA_count] in K. change (liveA_hit kind (hk, p, n)) with (liveA_hit kind (hk, 0, 0)) in K. fold inc in K.
      eapply (IH RNG Q GP SPE S1 V FB kind (acc + inc) (hA + 24) m F fc x1 x5 x6 x7);
        [lia| lia| lia| cbn [length] in *; lia| lia| cbn [length] in *; lia| exact HWF'| exact HNN'
        | cbn [length] in *; lia| exact VH'| exact MI| exact RV| exact RI|].
      intros y10 y11 y13 y14. replace (acc + inc + liveA_count kind (e :: post')) with (acc + (inc + liveA_count kind (e :: post'))) by lia.
      apply K.
  Qed.

  (** the live arm (a1 = prog, a3 = fe, a4 = pc - 1, a5 = pc): avail = fe - pc <= 1 -> the short tail (a1 = .str.15);
      else kind := prog[pc], want := prog[pc+1] (each after its shadow byte, V.pc stored after each); kind > 64 -> the
      range line (a1 = .str.16, a2 = kind, ra = A_TR_VUJ); else &h from s11, the count loop over h (no shadow checks),
      a5 = pass / FAIL, a1 = .str.17, the note at +0x4ba8 (a2 = kind, a3 = want, a4 = got, ra = VCMP3). want IS IN s2 AND
      got IN s3 *)
  Lemma A_tr_VLV : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x12 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> u8ro psegs m (mv_prog v) payload ->
    Z.of_nat (length payload) = mv_prog_len v -> mv_pc v <= mv_frame_end v -> mv_frame_end v <= mv_prog_len v ->
    0 <= mv_prog v -> mv_prog v + mv_prog_len v <= 2^47 -> (mv_prog v + mv_prog_len v <= V \/ V + VSIZE <= mv_prog v) ->
    shz0 psegs m (mv_prog v) (mv_prog_len v) -> amem_rng V VSIZE -> Forall (fun e => 0 <= fst (fst e)) (mv_h v) ->
    rng RNG V VSIZE -> rng RNG (mv_prog v) (mv_prog_len v) ->
    rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    let kind := zbyte_at payload (mv_pc v) in
    let want := zbyte_at payload (mv_pc v + 1) in
    (* short *)
    (forall y10 : word, mv_frame_end v - mv_pc v <= 1 ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 y10 (Z_to_bv 64 AddrA.d_dsl____str__15)
                                     x12 (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v))
                                     x16 x17 x18 x19 (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_VS0) fc None m (seg_rom psegs))) ->
    (* kind out of range *)
    (forall (m' : word -> option byte) (y13 y14 : word), 1 < mv_frame_end v - mv_pc v -> 64 < kind ->
       VAT psegs m' V (set_pc v (mv_pc v + 2)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_VUJ) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d_dsl____str__16) (Z_to_bv 64 kind) y13 y14 (Z_to_bv 64 (mv_pc v))
                                     x16 x17 (Z_to_bv 64 want) x19 (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    (* the want/got line *)
    (forall (m' : word -> option byte), 1 < mv_frame_end v - mv_pc v -> kind <= 64 ->
       VAT psegs m' V (set_pc v (mv_pc v + 2)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       let got := liveA_count kind (mv_h v) in
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_VCMP3) x5 x6 x7 (Z_to_bv 64 V)
                                     (Z_to_bv 64 AddrA.d_dsl____str__17) (Z_to_bv 64 kind) (Z_to_bv 64 want) (Z_to_bv 64 got)
                                     (Z_to_bv 64 (if want =? got then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8))
                                     x16 x17 (Z_to_bv 64 want) (Z_to_bv 64 got) (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 (Z_to_bv 64 (mv_prog v)) x12
                                  (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v - 1)) (Z_to_bv 64 (mv_pc v))
                                  x16 x17 x18 x19 x20 x28 x29 x30 x31) F (Z_to_bv 64 (vop_targetA 4)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF MI PB PL LE FEL P0 PPB SEP SZP VAM HNN RV RP FPS RI kind want KS KR KN.
    unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_prog v WF) as R3.
    pose proof (wf_prog_len v WF) as R4. unfold zu64 in R1, R2, R3, R4.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    unfold vop_targetA, A_V_stmts.A_V_ENTRY, A_V_stmts.A_V_LIVE. cbn [Z.eqb Pos.eqb]. cbv iota.
    vat_open V0.
    (* sub a0,a3,a5 ; bltu s5,a0 *)
    zstep. zstep.
    destruct (Z.le_gt_cases (mv_frame_end v - mv_pc v) 1) as [LE1|GT1].
    - (* short: li s4,1 ; auipc ; a1 = .str.15 ; j A_TR_VS0 *)
      brF_f Br. clear Br. zstep. zstep. zstep. zstep. unfold A_TR_VS0 in KS. eapply KS. exact LE1.
    - brF_t Br. clear Br.
      pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
      pose proof SZP as SZPr. unfold shz0, shadow_of, SHB in SZPr.
      pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
      set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
      assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
      { unfold NP, nshz. rewrite Z2Nat.id; [lia|]. pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
      assert (HNP : Z.of_nat (length (repeat (Z_to_bv 8 0) NP)) = Z.of_nat NP) by (rewrite repeat_length; reflexivity).
      assert (NPv : Z.of_nat NP = Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 + 1).
      { unfold NP, nshz. rewrite Z2Nat.id; [reflexivity|].
        pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
      assert (SDJ : Z.shiftr (mv_prog v) 3 + 2147450880 + Z.of_nat NP <= V
                    \/ V + 648 <= Z.shiftr (mv_prog v) 3 + 2147450880).
      { rewrite NPv. clear - VAM P0 PPB PL FEL GT1 R1 R4. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in VAM. Z.div_mod_to_equations. lia. }
      pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia)) as M10.
      pose proof (shr3_mono (mv_prog v + mv_pc v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M20.
      pose proof (shr3_mono (mv_prog v) (mv_prog v + (mv_pc v + 1)) ltac:(lia) ltac:(lia)) as M11.
      pose proof (shr3_mono (mv_prog v + (mv_pc v + 1)) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M21.
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (bkd & NBkd & ZBkd).
      destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (bw & NBw & ZBw).
      (* kind: +0x2ed4 bltu pc,fe (taken) ; a4 = pc + 1 ; a0 = prog + pc ; sd ; srl ; add s6 *)
      zstep. brF_t Br. clear Br.
      zstep. replace (mv_pc v - 1 + 2) with (mv_pc v + 1) by lia.
      zstep. zstep. zstep. zstep.
      unfold SHB.
      shz_rd SZPr (Z.shiftr (mv_prog v + mv_pc v) 3 - Z.shiftr (mv_prog v) 3).
      (* lb ; beqz (taken: stub +0x5e34 not reached) ; lbu a2 = kind ; j +0x43d0 *)
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) bkd (wa (mv_prog v + mv_pc v)) PB NBkd ltac:(lia) eq_refl) as RBkd.
      zstep. zstep.
      (* want: +0x43d0 ld pc ; bgeu pc,fe (not taken) ; a3 = pc + 2 ; a0 = prog + pc + 1 ; sd ; srl ; add s6 *)
      zstep. zstep. brF_f Br. clear Br.
      zstep. zstep. zstep. zstep. zstep.
      shz_rd SZPr (Z.shiftr (mv_prog v + (mv_pc v + 1)) 3 - Z.shiftr (mv_prog v) 3).
      (* lb ; beqz (taken: stub +0x5e80 not reached) ; li s4,1 ; lbu s2 = want ; j +0x440c *)
      zstep. zstep. first [if_true| if_false].
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v + 1) bw (wa (mv_prog v + (mv_pc v + 1))) PB NBw ltac:(lia) eq_refl) as RBw.
      zstep. zstep. zstep.
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V1 : VAT psegs mx V (set_pc v (mv_pc v + 2))) by (vat_close; eassumption) end.
      pose proof (bv_unsigned_in_range 8 bkd) as BRk. pose proof (bv_unsigned_in_range 8 bw) as BRw.
      unfold bv_modulus in BRk, BRw. change (2 ^ Z.of_N 8) with 256 in BRk, BRw.
      fold kind in ZBkd. rewrite <- ZBkd. fold want in ZBw. rewrite <- ZBw.
      (* +0x440c li a0,64 ; bgeu 64,kind *)
      zstep. zstep.
      destruct (Z.le_gt_cases kind 64) as [LE64|GT64].
      + brF_t Br. clear Br.
        (* +0x4420 li s3,0 ; mv a0,s11 ; the loop *)
        zstep. zstep.
        pose proof V1 as V1c. clear V0.
        assert (HL2 : length (mv_h (set_pc v (mv_pc v + 2))) = NHANDLES) by (cbn; exact HL).
        apply (proj1 (VAT_hsplit psegs _ V (set_pc v (mv_pc v + 2)) HL2)) in V1.
        destruct V1 as (VLO & VH & VHI). cbn [mv_h set_pc] in VH.
        pose proof (liveA_count_range kind (mv_h v)) as LCR. unfold NHANDLES in HL. rewrite HL in LCR.
        eapply (A_tr_VLVloop (mv_h v) RNG Q GP SPE S1 V FB kind 0 (V + 192) _ F fc);
          [lia| unfold VSIZE; lia| lia| rewrite HL; lia| lia| rewrite HL; cbn; lia| exact HWF| exact HNN| rewrite HL; cbn; lia
          | exact VH| eassumption| exact RV| exact RI|].
        intros y10 y11 y13 y14. replace (0 + liveA_count kind (mv_h v)) with (liveA_count kind (mv_h v)) by lia.
        unfold lregs0, A_TR_VLVX.
        (* +0x4450 beq s2,s3 ; a5 = pass / FAIL ; a1 = .str.17 ; j +0x4ba8 ; a0 = V ; a3 = want ; a4 = got ; jal *)
        cbv zeta in KN. unfold A_TR_VCMP3 in KN.
        zstep.
        destruct (Z.eqb_spec want (liveA_count kind (mv_h v))) as [E|N].
        * brF_t Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          eapply KN; [lia| exact LE64| exact V1c| eassumption| eassumption| eassumption].
        * brF_f Br. clear Br. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          eapply KN; [lia| exact LE64| exact V1c| eassumption| eassumption| eassumption].
      + brF_f Br. clear Br.
        (* +0x4414 auipc ; a1 = .str.16 ; j +0x4bd8 ; a0 = V ; jal dsl_vnote (ra A_TR_VUJ) *)
        zstep. zstep. zstep. zstep. zstep.
        unfold A_TR_VUJ in KR. eapply KR; [lia| exact GT64| exact V1| eassumption| eassumption| eassumption].
  Qed.
End TrV3A.

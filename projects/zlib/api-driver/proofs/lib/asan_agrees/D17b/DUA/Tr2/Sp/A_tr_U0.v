(*                         (row A_S07_U0,    ;        route A_tr_U0, A_fr_U0, A_fr_U0p):                           = the r2 twin of
          's D17b/DUA/Sp/A_tr_U0.v (Orig/ owner text r0, replay-free; relabelled to the r2 ASan pin          by symbol plus offset:
   loop head target_run+0x5ff4, common end +0x603c, tail +0x605c; entry A_TR_UNR0 +0x5ff0, teardown A_TR_TD0 +0x6094, both from
   r2 A_tr_J). Same lemma names. r2 changes, FORCED by the r2 code (read target_run+0x5ff0 .. +0x6094) and r2 register roles:
   - the register file is r2 A_tr_J.lregs0 GP SPE S1 V FB (V in s10, the shadow base SHB in s6, s5 = 1; the count stays in s2):
     the 11-15 file's raw shadow value SHF becomes the fake frame base FB; T98 states its file with lregs0 (no mkR restated);
   - the shadow address of prog[pc] is (prog + pc) >> 3 + s6 (11-15: + s8); the FAIL line's failed := 1 is sw s5 (s5 = 1);
   - the pure parts ucnt / ubody_vmc / uloopv / utail_vmc and their lemmas: D17b/DP/Tr2/Sp/P_tr_U0, the pure part of the 11-15
     D17b/DP/Sp/P_tr_U0 word for word (      holds that 11-15 text only as a .v that does not compile in r2: its image walks are
     the 11-15 plain code), over the r2 frame header copy D17b.DP.Tr2.Sp.P_frame_hdr, the one A_frame_hdrF's post uses;
   - imports: the 11-15 UBSan-image U_fetch / U_frame_hdr / U_tr_U0 -> P_frame_hdr (Tr2) + P_tr_U0 (Tr2) (fetch_pre from A_frame_hdrF);
     D17b/DUA and D17b/DUA/Sp modules -> their r2 ports under D17b/DUA/Tr2 and D17b/DUA/Tr2/Sp.
   The 11-15 header follows; its addresses are the 11-15 image's. *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER TEXT r0:       's DUA/Sp/A_tr_U0
   (dsl_unreached's raw walk, footprint form) PORTED TO THE ORIGINAL's CODE by the side-by-side map
   (rows 1787 .. 1828: 41 instructions, each the patched one under the register map). Raw walks: they do not depend on
   the fragments' statements (Orig/DUA/Sp/ASpFrags).
   Code: li s2,0 ; the count loop's head (the count in s2): mv a0,V ; jal dsl_frame_hdr (A_frame_hdrF_spec, at sp = s1) ;
   a VM frame (raw = 255) counts when frame_end = pc or prog[pc] is neither      nor ALLOCS, the byte read after its shadow
   byte ; pc := frame_end and the loop test ; after the loop: n = 0 goes to the teardown; otherwise n_chk += n,
   n_fail += n, failed := 1 and the FAIL line's dsl_vnote(V, .str.35, n, step_max) call, returning to the teardown.
   sp = s1 = S1 (the callees' stack lies under the frame base). The pure parts (ucnt, ubody_vmc, uloopv, utail_vmc) are U's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import A_u16 ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr.   (* r2 one copy: frame_hdr_fun, hdr_*, hdr_post_vmc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_tr_U0.     (* ucnt / ubody_vmc / uloopv / utail_vmc: the pure part, over Tr2 P_frame_hdr *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_frame_hdrF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_TR_U0L : Z := AddrA.f_target_run + 0x5ff4.   (** the count loop's head: mv a0,s10 ; jal dsl_frame_hdr *)
Definition A_TR_U0E : Z := AddrA.f_target_run + 0x603c.   (** the iteration's common end: pc := frame_end ; loop test *)
Definition A_TR_U0T : Z := AddrA.f_target_run + 0x605c.   (** after the loop: beqz s2 -> the teardown *)

Section TrU0.
  Context {rc : runConstT}.

  (** + 0x5ff0, dsl_unreached's head: li s2,0 *)
  Lemma A_tr_U0_head : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) x19 x20
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_U0L) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                  x28 x29 x30 x31) F (Z_to_bv 64 A_TR_UNR0) fc None m (seg_rom psegs)).
  Proof. intros until x31. intros K. unfold lregs0 in *. unfold A_TR_UNR0. zstep. unfold A_TR_U0L in K. exact K. Qed.

  (** the common end + 0x603c: ld prog_len ; ld frame_end ; sd pc := frame_end ; bltu -> the head, else j the tail *)
  Lemma A_tr_U0_end : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (v1 : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v1 -> vmc_wf v1 -> mem_inv psegs m -> rng RNG V VSIZE ->
    (forall (m' : word -> option byte),
       VAT psegs m' V (set_pc v1 (mv_frame_end v1)) -> munch [(V + 16, V + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_prog_len v1)) (Z_to_bv 64 (mv_frame_end v1))
                                     x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 (if mv_frame_end v1 <? mv_prog_len v1 then A_TR_U0L else A_TR_U0T)) fc None m'
                              (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_U0E) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB V0 WF MI RV K. unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 16, V + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_prog_len v1 WF) as R1. pose proof (wf_frame_end v1 WF) as R2. unfold zu64 in R1, R2.
    unfold A_TR_U0E. vat_open V0.
    zstep. zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_frame_end v1) (mv_prog_len v1)) as [LT|GE].
    - brF_t Br. clear Br.
      replace (mv_frame_end v1 <? mv_prog_len v1) with true in K by (symmetry; apply Z.ltb_lt; exact LT).
      unfold A_TR_U0L in K. eapply K; [vat_close; eassumption| eassumption| eassumption| eassumption].
    - brF_f Br. clear Br. zstep.
      replace (mv_frame_end v1 <? mv_prog_len v1) with false in K by (symmetry; apply Z.ltb_ge; exact GE).
      unfold A_TR_U0T in K. eapply K; [vat_close; eassumption| eassumption| eassumption| eassumption].
  Qed.

  (** one iteration from the head: the header, the count, pc := frame_end, the loop test *)
  Lemma A_tr_U0_body : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo n : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
    VAT psegs m V v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre V v payload ->
    stk psegs m lo S1 -> lo + 16 <= S1 -> ATOP <= lo -> V + VSIZE <= lo -> mv_prog v + mv_prog_len v <= lo ->
    mv_pc v < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m V VSIZE -> shz0 psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng V VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrA.img_hi <= V ->
    rng RNG lo (S1 - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= n -> n + 1 < 2^64 ->
    (forall (m' : word -> option byte) (y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 : word),
       VAT psegs m' V (ubody_vmc v payload) -> u8ro psegs m' (mv_prog v) payload -> stk psegs m' lo S1 ->
       munch [(V + 16, V + 40); (S1 - 16, S1)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       shbase_ok psegs m' -> shz0 psegs m' V VSIZE -> shz0 psegs m' (mv_prog v) (mv_prog_len v) ->
       ExecF.evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB y1 y5 y6 x7 y10 y11 y12 y13 y14 y15 y16 y17
                     (Z_to_bv 64 (n + ucnt (mv_prog_len v) payload (mv_pc v))) x19 x20 x28 x29 x30 x31)
             F (Z_to_bv 64 (if hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v then A_TR_U0L else A_TR_U0T)) fc None m'
             (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x19 x20
                                  x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_U0L) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V0 PB MI PRE ST LO LOA VLO SEPP PCL SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS N0 N1 K.
    pose proof PRE as (WF & AL8 & VP & VB & PL & PCPL & PP & SEP). unfold VSIZE in VB, FV.
    pose proof (wf_pc v WF) as R3. pose proof (wf_prog_len v WF) as R4. pose proof (wf_prog v WF) as R5.
    unfold zu64 in R3, R4, R5.
    pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as (HB1 & HB2 & HB3).
    pose proof (hdr_fe_gt (mv_prog_len v) payload (mv_pc v) ltac:(lia)) as HG.
    pose proof (munch_refl [(V + 16, V + 40); (S1 - 16, S1)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (VPB : V + VSIZE <= 2^47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (PPB : mv_prog v + mv_prog_len v <= 2^47) by (unfold amem_rng, HIGHMEM_LO, SHB in RP; lia).
    unfold lregs0. unfold A_TR_U0L.
    (* mv a0,s10 ; jal dsl_frame_hdr *)
    zstep. zstep.
    call (A_frame_hdrF_spec RNG S1 V v payload lo).
    all: try (first [eassumption | (unfold VSIZE in *; lia)]).
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    match goal with H : VAT psegs m1 V (hdr_post_vmc v payload) |- _ => rename H into V2 end.
    match goal with H : stk psegs m1 lo S1 |- _ => rename H into ST2 end.
    match goal with H : u8ro psegs m1 (mv_prog v) payload |- _ => rename H into PB2 end.
    match goal with H : mem_inv psegs m1 |- _ => rename H into MI2 end.
    match goal with H : shbase_ok psegs m1 |- _ => rename H into SHB2 end.
    match goal with H : shz0 psegs m1 V VSIZE |- _ => rename H into SZV2 end.
    match goal with H : shz0 psegs m1 (mv_prog v) (mv_prog_len v) |- _ => rename H into SZP2 end.
    match goal with H : munch _ m m1 |- _ => rename H into MU1 end.
    match goal with H : wmono psegs m m1 |- _ => rename H into WM1 end.
    (* the common end + 0x603c, reached with the count register = n + ucnt on every path *)
    assert (T98 : forall (c : Z) (y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 : word),
      c = n + ucnt (mv_prog_len v) payload (mv_pc v) ->
      ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB y1 y5 y6 x7 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 c) x19 x20
                                    x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_U0E) fc None m1 (seg_rom psegs))).
    { intros c y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 ->.
      eapply (A_tr_U0_end RNG Q GP SPE S1 V FB (hdr_post_vmc v payload) m1 F fc);
        [exact VIM| unfold VSIZE in *; lia| exact V2| apply (hdr_post_wf v payload WF); lia| exact MI2| exact FV|].
      intros m' V' MUe WMe MIe.
      assert (DJ : forall A k, (A + k <= V + 16 \/ V + 24 <= A) -> disjoint_from [(V + 16, V + 24)] A k)
        by (intros A k H; cbn; split; [lia| exact I]).
      assert (WA : ASpKit.win_amem [(V + 16, V + 24)])
        by (constructor; [cbn [fst snd]; unfold amem_rng, HIGHMEM_LO, SHB, VSIZE in *; lia| constructor]).
      eapply K.
      - exact V'.
      - eapply u8ro_transport; [exact PB2| exact MUe| apply DJ; unfold VSIZE in *; lia].
      - eapply stk_transport_disjoint; [exact ST2| exact MUe| exact WMe| apply DJ; unfold VSIZE in *; lia].
      - eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MUe]]. unfold sub_fp; cbn [outside]; intros; lia.
      - eapply wmono_trans; [exact WM1| exact WMe].
      - exact MIe.
      - destruct SHB2 as [G1 G2]. unfold A_SHGOT, A_SHVAR in *.
        split; (eapply rw_cells_transport; [eassumption| exact MUe| exact WMe|
                apply DJ; unfold A_SHGOT, A_SHVAR; cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia]).
      - eapply ASpKit.shz0_munch_band; [exact SZV2| exact MUe| exact WA| lia| unfold VSIZE; lia| lia].
      - eapply ASpKit.shz0_munch_band; [exact SZP2| exact MUe| exact WA| lia| lia| lia]. }
    vat_open V2. unfold hdr_post_vmc in V2. vmcbn_in V2.
    set (raw := hdr_raw (mv_prog_len v) payload (mv_pc v)) in *.
    set (pc' := hdr_pc (mv_prog_len v) payload (mv_pc v)) in *.
    set (fe := hdr_fe (mv_prog_len v) payload (mv_pc v)) in *.
    assert (UC : ucnt (mv_prog_len v) payload (mv_pc v) =
                 (if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0)).
    { unfold ucnt. subst raw pc' fe. unfold hdr_raw, hdr_pc, hdr_fe.
      destruct (frame_hdr_fun (mv_prog_len v) payload (mv_pc v)) as [[a b] c]. reflexivity. }
    (* li a1,255 ; bne raw,255 -> the common end *)
    zstep. zstep.
    destruct (Z.eqb_spec raw 255) as [E255|N255].
    2:{ (* not a VM frame: no count *)
        brF_t Br. clear Br. apply (T98 n). rewrite UC. lia. }
    brF_f Br. clear Br.
    (* ld pc ; ld frame_end ; beq fe,pc -> count *)
    zstep. zstep. zstep.
    destruct (Z.eqb_spec fe pc') as [EQ|NE].
    { brF_t Br. clear Br. (* + 0x6038: add s2,s2,1 *) zstep.
      apply (T98 (n + 1)). rewrite UC. lia. }
    brF_f Br. clear Br.
    (* ld prog ; add a0 = prog + pc ; srl ; add s6 ; lb shadow ; bnez (not taken) *)
    pose proof SZP2 as SZPr. unfold shz0, shadow_of, SHB in SZPr.
    pose proof FPS as FPSr. unfold shadow_of, SHB in FPSr.
    set (NP := nshz (mv_prog v) (mv_prog_len v)) in *.
    assert (NPB : Z.shiftr (mv_prog v + mv_prog_len v - 1) 3 - Z.shiftr (mv_prog v) 3 < Z.of_nat NP).
    { unfold NP, nshz. rewrite Z2Nat.id; [lia|]. pose proof (shr3_mono (mv_prog v) (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)). lia. }
    pose proof (shr3_mono (mv_prog v) (mv_prog v + pc') ltac:(lia) ltac:(lia)) as M1.
    pose proof (shr3_mono (mv_prog v + pc') (mv_prog v + mv_prog_len v - 1) ltac:(lia) ltac:(lia)) as M2.
    zstep. zstep. zstep. zstep.
    unfold SHB.   (* s6 holds the literal shadow base, as the read fact's address *)
    shz_rd SZPr (Z.shiftr (mv_prog v + pc') 3 - Z.shiftr (mv_prog v) 3).
    zstep. zstep. if_false.
    (* lbu b = prog[pc] ; ori ; li 8 ; beq (b|8),8 -> no count *)
    destruct (nth_error_in payload pc' ltac:(lia) ltac:(lia)) as (b & NB & ZB).
    pose proof (u8ro_read psegs _ (mv_prog v) payload pc' b (wa (mv_prog v + pc')) PB2 NB ltac:(lia) eq_refl) as RB.
    pose proof (zbyte_at_range payload pc') as BR.
    pose proof (lor_lt_pow2 (zbyte_at payload pc') 8 8 ltac:(change (2^8) with 256; lia) ltac:(cbn; lia)) as LR.
    change (2^8) with 256 in LR.
    zstep. zstep. zstep. zstep. rewrite <- ZB.
    destruct (Z.eqb_spec (Z.lor (zbyte_at payload pc') 8) 8) as [B8|NB8].
    - brF_t Br. clear Br.
      apply (T98 n). rewrite UC. lia.
    - brF_f Br. clear Br. (* + 0x6038: add s2,s2,1 *) zstep.
      apply (T98 (n + 1)). rewrite UC. lia.
  Qed.

  (** the whole do-while: iterate [A_tr_U0_body] (fuel = any bound on prog_len - pc) *)
  Lemma A_tr_U0_loop : forall (fuel : nat) (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo n : Z) (v : vmc)
      (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
    VAT psegs m V v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre V v payload ->
    stk psegs m lo S1 -> lo + 16 <= S1 -> ATOP <= lo -> V + VSIZE <= lo -> mv_prog v + mv_prog_len v <= lo ->
    mv_pc v < mv_prog_len v ->
    shbase_ok psegs m -> shz0 psegs m V VSIZE -> shz0 psegs m (mv_prog v) (mv_prog_len v) ->
    amem_rng V VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrA.img_hi <= V ->
    rng RNG lo (S1 - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    0 <= n -> n + Z.of_nat fuel < 2^63 -> mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
    (forall (m' : word -> option byte) (y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 : word),
       let '(n', v') := uloopv fuel v payload n in
       VAT psegs m' V v' -> stk psegs m' lo S1 ->
       munch [(V + 16, V + 40); (S1 - 16, S1)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB y1 y5 y6 x7 y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 n') x19 x20 x28 x29 x30 x31)
             F (Z_to_bv 64 A_TR_U0T) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x19 x20
                                  x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_U0L) fc None m (seg_rom psegs)).
  Proof.
    induction fuel as [|f IH]; intros until x31;
      intros V0 PB MI PRE ST LO LOA VLO SEPP PCL SHB0 SZV SZP RV RP VIM FSTK FIMG FV FVS FP FPS N0 NF FU K;
      [exfalso; cbn in FU; lia|].
    rewrite Nat2Z.inj_succ in NF, FU.
    pose proof PRE as (WF & _ & _ & _ & PL & PCPL & PP & SEP).
    pose proof (wf_pc v WF) as R3. unfold zu64 in R3.
    pose proof (ucnt_range (mv_prog_len v) payload (mv_pc v)) as C.
    pose proof (ubody_facts v payload WF ltac:(lia)) as (E1 & E2 & E3 & E4 & E5). rewrite E3 in E5.
    eapply (A_tr_U0_body RNG Q GP SPE S1 V FB lo n v payload m F fc);
      [exact V0| exact PB| exact MI| exact PRE| exact ST| exact LO| exact LOA| exact VLO| exact SEPP| exact PCL
      | exact SHB0| exact SZV| exact SZP| exact RV| exact RP| exact VIM| exact FSTK| exact FIMG| exact FV| exact FVS
      | exact FP| exact FPS| exact N0| lia|].
    intros m' y1 y5 y6 y10 y11 y12 y13 y14 y15 y16 y17 V' PB' ST' MU' WM' MI' SHB' SZV' SZP'.
    cbn [uloopv] in K.
    destruct (Z.ltb_spec (hdr_fe (mv_prog_len v) payload (mv_pc v)) (mv_prog_len v)) as [LT|GE].
    - (* iterate *)
      replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with true in K |- * by (symmetry; apply Z.ltb_lt; exact LT).
      cbv beta iota in K |- *.
      eapply (IH RNG Q GP SPE S1 V FB lo (n + ucnt (mv_prog_len v) payload (mv_pc v)) (ubody_vmc v payload) payload m' F fc);
        try (rewrite ?E1, ?E2, ?E3); try eassumption; try lia.
      + destruct PRE as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). split; [apply ubody_wf; [exact A1| lia]|].
        rewrite E1, E2, E3. repeat split; try assumption; lia.
      + intros m'' z1 z5 z6 z10 z11 z12 z13 z14 z15 z16 z17.
        specialize (K m'' z1 z5 z6 z10 z11 z12 z13 z14 z15 z16 z17).
        destruct (uloopv f (ubody_vmc v payload) payload (n + ucnt (mv_prog_len v) payload (mv_pc v))) as [n' v'] eqn:EU.
        try rewrite EU in K. cbv beta iota in K.
        intros V'' ST'' MU'' WM'' MI''.
        eapply K; [exact V''| exact ST''| | eapply wmono_trans; [exact WM'| exact WM'']| exact MI''].
        eapply munch_trans; [exact MU'| exact MU''].
    - (* done *)
      replace (hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v) with false in K |- * by (symmetry; apply Z.ltb_ge; exact GE).
      cbv beta iota in K |- *. eapply K; [exact V'| exact ST'| exact MU'| exact WM'| exact MI'].
  Qed.

  (** after the loop, + 0x605c: n = 0 -> the teardown; n <> 0 -> n_chk += n ; n_fail += n ; failed := s5 (= 1) ; the FAIL
      line's dsl_vnote(V, .str.35, n, step_max) with ra = the teardown *)
  Lemma A_tr_U0_tail : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB n : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= n -> mv_n_chk v + n < 2^64 -> mv_n_fail v + n < 2^64 ->
    VAT psegs m V v -> vmc_wf v -> mem_inv psegs m -> rng RNG V VSIZE ->
    (n = 0 -> ExecF.evtF psegs RNG Q
                (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x19 x20 x28 x29 x30 x31)
                    F (Z_to_bv 64 A_TR_TD0) fc None m (seg_rom psegs))) ->
    (forall (m' : word -> option byte), n <> 0 ->
       VAT psegs m' V (utail_vmc v n) -> munch [(V + 120, V + 140)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       ExecF.evtF psegs RNG Q
         (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_TD0) x5 x6 x7 (Z_to_bv 64 V) (Z_to_bv 64 AddrA.d___str__35)
                     (Z_to_bv 64 n) (Z_to_bv 64 (mv_step_max v)) x14 x15 x16 x17 (Z_to_bv 64 n) x19 x20 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) x19 x20
                                  x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_U0T) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB N0 B1 B2 V0 WF MI RV K0 K1. unfold lregs0 in *. unfold VSIZE in *.
    pose proof (munch_refl [(V + 120, V + 140)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (wf_n_chk v WF) as R1. pose proof (wf_n_fail v WF) as R2. pose proof (wf_step_max v WF) as R3.
    unfold zu64 in R1, R2, R3.
    unfold A_TR_U0T.
    (* beqz n -> the teardown *)
    zstep. destruct (Z.eq_dec n 0) as [E0|NE0].
    { brF_t Br. clear Br. unfold A_TR_TD0 in K0. apply (K0 E0). }
    brF_f Br. clear Br.
    vat_open V0.
    (* ld n_chk ; ld n_fail ; ld step_max ; add ; add ; sd ; sd ; sw s5 ; auipc ; add ; mv a0 ; mv a2 ; jal dsl_vnote *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    unfold A_TR_TD0 in K1.
    eapply (K1 _ NE0); [unfold utail_vmc; vat_close; eassumption| eassumption| eassumption| eassumption].
  Qed.
End TrU0.

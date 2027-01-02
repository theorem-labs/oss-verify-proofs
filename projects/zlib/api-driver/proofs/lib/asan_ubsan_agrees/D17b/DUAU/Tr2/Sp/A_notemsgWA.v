(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* the both twin of                      (template md5                                 ): a RE-WALK of note_msg on the both image (ASan + UBSan), seat B (            ),           ; Requires and qualified names of ASan-bound texts moved under Both. by                                   , the walk by hand *)
(* reloc14 9cc5b6c8a5b6864432b02af1b2185d49 *)
(*         (the ASan note_msg site's walk, r0           ): note_msg(V, s) (       , 160 bytes) on the dsl both
   image in the footprint form (listing                                           l.91004-     ): a 32-byte frame (ra
   at +24, s0 at +16, s1 at +8); UBSan's alignment check of s (and a2,a1,7 ; bnez -> unimp: from (pv + 48) mod 8 = 0);
   the shadow check of s->msg's cell (s + 48, through the GOT shadow base); s1 = msg; then
   [nmA_run] msg = NULL: ra / s0 / s1 and sp restored, the jump to dsl_note(V, "  msg none\n"); otherwise strlen(msg)
   through the interceptor from the frame's sp (A_serStrA.strlen_okA), ra / s0 / s1 and sp restored, the jump to
   dsl_report(V, "  msg", 0, msg, len).
   Against the ASan code: one check more (the alignment); `mv s0,a0` stands before the shadow base's load; the
   shadow base goes through a0 / a2 and the cell's address is in a0 (ASan: a2 and a1); the NULL path writes a2 only
   (ASan: a2 and a3). The statement is the template's, word for word. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serStrA.   (* strlen_okA (port_r4 NAME: A_tr_IA -> A_serStrA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.          (* strlen_keptA (    from A_tr_IA, below) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.                     (* strlen_keptA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(* a shadow check's bnez on a literal 0 byte: not taken (A_reportWA.rp_shk) *)
Ltac nm_shk :=
  first [ if_false
        | lazymatch goal with |- evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (evtF s r q (MS R Fr b x y z w)) end
        | idtac ].

Definition A_NM : Z := AddrAU.f_note_msg.                           (** note_msg's entry on the AU pin *)
(* RETARGET (           , by CONTENT,                 over the AU pin's unstripped ELF): the 11-15 .str.82 / .str.83 are the AU
   .str.81 ("  msg") / .str.82 ("  msg none\n"): dsl.c's AU numbering is one lower after .str.38 (retarget_r5 REVIEW-STR) *)
Definition A_NM_STR : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__81.                      (** "  msg" *)
Definition A_NM_NONE : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__82.                     (** "  msg none\n" *)

(** what the strlen interceptor hands back:     from the 11-15 Both D17b/Both/DUA/Sp/A_tr_IA.v l.271-276 (Section I23A), word
    for word, module paths to the AU tree. A_tr_IA has no AU twin (             GONE; its strlen_okA lives in             );
    no AU text defined strlen_keptA before (                  ), so this is its home for now. *)
Definition strlen_keptA (m m' : word -> option byte) (sp : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK) m m'
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK
  /\ (forall x, m x <> None -> m' x <> None) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'.

Section NmA.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [nmA_run] note_msg from its entry at sp (a0 = V, a1 = pv) to dsl_note's entry (msg = NULL) or dsl_report's (a
      string, through strlen from the frame's sp - 32); both at sp with ra / s0 / s1 restored. The msg cell's word is
      ma; its shadow byte is zero *)
  Lemma nmA_run : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (lo sp vA pv ma : Z)
      (str slack : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> lo + 32 <= sp -> HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
    mem_inv psegs m -> shbase_ok psegs m ->
    rw_cells psegs m (pv + 48) [C8 (wz ma)] -> (pv + 48) mod 8 = 0 -> 0 < pv -> (pv + 56 <= lo \/ sp <= pv + 48) ->
    pv + 56 <= 2 ^ 47 -> u8ro psegs m (shadow_of (pv + 48)) [Z_to_bv 8 0] ->
    rng RNG (sp - 32) 32 -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG (pv + 48) 8 -> rng RNG (shadow_of (pv + 48)) 1 ->
    (* msg = NULL *)
    (ma = 0 -> forall (m' : mem) (y12 y13 : word),
       munch [(sp - 32, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz A_NM_NONE) y12 y13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_note) fc None m' (seg_rom psegs))) ->
    (* a string: strlen's premises after the frame's stores, and the jump to dsl_report after it *)
    (ma <> 0 -> forall (m' : mem), munch [(sp - 32, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk psegs m' lo sp -> A_serStrA.strlen_okA RNG m' (sp - 32) ma str slack) ->
    (ma <> 0 -> forall (m1 m' : mem) (z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(sp - 32, sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 -> stk psegs m1 lo sp ->
       strlen_keptA m1 m' (sp - 32) -> stk psegs m' lo sp ->
       evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 z5 z6 z7 x8 x9 (wz vA) (wz A_NM_STR) (wz 0) (wz ma)
                                 (wz (Z.of_nat (length str))) z15 z16 z17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
                            F (wz AddrAU.f_dsl_report) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_NM) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG m lo sp vA pv ma str slack x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31 ST LO HL SPH S16 MI SHB0 MC MC8 PV0 PVS PVH MSH RF RIMG RMC RMS K0 SOK K1.
    pose proof SHB0 as [GOT SHV]. unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold A_NM, A_NM_STR, A_NM_NONE in *.
    unfold shadow_of in MSH, RMS.
    (* the msg cell's shadow byte lies below the stack, so the frame's stores keep it *)
    assert (MSL : (pv + 48) ≫ 3 + SHB + 1 <= sp - 32).
    { unfold HIGHMEM_LO, SHB in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    destruct (stk_carve psegs m lo sp 32 ST ltac:(lia)) as [ST1 [junk FRj]].
    change (Z.of_nat 32) with 32 in ST1, FRj.
    pose proof (rw_cells_split_CB psegs m (sp - 32) [] 32 junk [] [8%nat; 8%nat; 8%nat; 8%nat] FRj eq_refl) as FR4.
    cbn [app mk_CB_cells] in FR4.
    assert (SPL : 0x10007fff8000 <= sp - 32) by (unfold HIGHMEM_LO in HL; lia).
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (PV8 : pv mod 8 = 0) by (clear - MC8; Z.div_mod_to_equations; lia).
    (* add sp,-32 ; sd ra,24 ; sd s0,16 ; sd s1,8 *)
    zstep. replace (sp + -32) with (sp - 32) by lia. zstep. zstep. zstep.
    (* and a2,a1,7 ; bnez a2 -> unimp: UBSan's alignment check of s, not taken (pv is 8-aligned) *)
    zstep. zstep. rewrite (land7_mod8 pv) by lia. first [brF_f U0; try clear U0| if_false].
    (* mv s0,a0 ; auipc a0 ; ld a0 (the GOT) ; ld a2 (the shadow base) ; addi a0,a1,48 ; srl a1 ; add a1 ; lbu a1 ; bnez a1 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (((pv + 48) mod 18446744073709551616) ≫ 3 + SHB) with ((pv + 48) ≫ 3 + SHB)
      by (rewrite Z.mod_small by lia; reflexivity).
    pose proof (u8ro_read psegs m0 ((pv + 48) ≫ 3 + SHB) [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa ((pv + 48) ≫ 3 + SHB + 0))
                  MSH eq_refl ltac:(lia) eq_refl) as RDS.
    rewrite Z.add_0_r in RDS.
    zstep. zstep. nm_shk.
    (* ld s1,0(a0) ; beqz s1 *)
    zstep. zstep.
    destruct (Z.eq_dec ma 0) as [M0|MN].
    - (* NULL: auipc a0 ; addi a1,a0,-840 ; mv a0,s0 ; ld ra ; ld s0 ; ld s1 ; addi sp,32 ; j dsl_note *)
      subst ma. brF_t G0. try clear G0.
      do 6 zstep. zstep. replace (sp - 32 + 32) with sp by lia. zstep.
      eapply K0; [reflexivity| exact MU| exact WM| exact MI| exact ST].
    - (* a string: strlen's premises at the frame's memory *)
      pose proof (SOK MN m0 MU WM MI ST) as SK.
      pose proof SK as (RD & NN & SL & S0 & SH & SHZ & AW & RTC & RRS & MI0 & HL0 & S47 & SZ0 & MAP & SEP & FIMG
                        & FSTK & FSTR & FWIN).
      brF_f G0. try clear G0.
      (* mv a0,s1 ; jal strlen *)
      zstep. zstep.
      assert (SPR : 0 <= sp - 32 < 2 ^ 64) by lia.
      eapply evtF_cut.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeF6a.strlen_run6aF_ok RNG); rewrite ?unsigned_lit by lia;
          try eassumption; try reflexivity. }
      cbv beta. intros ms' (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & AG & SZ' & WV & MI').
      rewrite unsigned_lit in AG, SZ' by lia.
      rewrite (ret_pc_even (addr! (AddrAU.f_note_msg + 0x4c))) by (cbn; lia).
      (* the frame and the stack after the interceptor: it wrote only below the frame and that window's shadow *)
      pose proof (A_zallocA.agree_out_munch _ m0 m' AG) as MUs.
      assert (WMs : wmono psegs m0 m') by (apply (ShadowKitA.wmono_grow psegs); exact WV).
      assert (FR5 : rw_cells psegs m' (sp - 32) [CB 8 (firstn 8 junk); C8 x9; C8 x8; C8 x1]).
      { eapply rw_cells_transport; [exact FR4| exact MUs| exact WMs|].
        unfold StackA.stk_out, A_zallocA.fr_ivs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
        cbn [cells_size csize Nat.add disjoint_from].
        split; [right; lia|]. split; [| exact I]. right.
        unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
      assert (STs : stk psegs m' lo sp)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dkitF.stk_wmonoA; [exact ST| unfold HIGHMEM_LO in HL; lia| exact WMs]).
      clear FR4.
      (* auipc ; addi a1 ; mv a4,a0 ; mv a0,s0 ; li a2,0 ; mv a3,s1 ; ld ra ; ld s0 ; ld s1 ; addi sp,32 ; j dsl_report *)
      do 9 zstep. zstep. replace (sp - 32 + 32) with sp by lia. zstep.
      eapply K1; [exact MN| exact MU| exact WM| exact MI| exact ST| | exact STs].
      split; [exact AG|]. split; [exact SZ'|]. split; [exact WV| exact MI'].
  Qed.
End NmA.

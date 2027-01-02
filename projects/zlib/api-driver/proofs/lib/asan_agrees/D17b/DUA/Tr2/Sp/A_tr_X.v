(*                        (              ,     ): r2 ASan pin          edition of the relabelled 11-15 A_tr_X (          
   relabel/e5). r2 changes: A_TR_X1 = target_run+0x6320 (11-15 +0x65b4); the magic written in decimal; A_tr_X (the prefix)
   is the r2 BRANCH-FREE return value from the ONE flag word s1 + 256 (seqz / addi / andi into s2; 11-15 read a status
   word and branched); the register files are r2's (A_tr_J.lregs0 over the fake frame base FB: s5 1, s6 SHB, s7
   shadow_of FB, s8 FB + 160, s9 V + 576, s10 V, s11 V + 192); the image footprint is the r2 image's
   (rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo), as ASpKitX.setshA_spec / sfreeA_spec take it; the relabel had
   matched the 11-15 image LENGTH to an unrelated symbol + offset by value). A_tr_X1 (set_shadow_f8, retired magic,
   stack_free_5, 13 restores, ret) is otherwise the 11-15 walk: the r2 instructions at +0x6320 .. +0x639c are the 11-15
   ones at +0x65b4 .. (                ). *)
(* s5,           , WITH ArmStmtA r4 (the conjunct `ac_sp F - 32 <= al_top`;             's ruling (A) on my note
   -2336): THE REAL FRAME's FOOTPRINT HERE IS 672 BYTES (`rng RNG S1 672`) WHERE THE EDITION BEFORE HAD 704: the frame's
   last 32 bytes can lie above al_top, and fpA's first clause gives no more. 2 place(s); nothing else differs
   from the edition before (                                ). By                                *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER TEXT r0 DRAFT:           's
   DUA/Sp/A_tr_X (target_run's return, raw walk, footprint form) PORTED TO THE ORIGINAL's CODE by the side-by-side
   map (                                                     , rows 2184 .. 2219: the same instructions). No
   mover's twin of this text is in the round's tree. A raw walk: it does not depend on the fragments' statements.
   Code (target_run + 0x65a4): ld s2,256(s1) [status] ; ld a0,248(s1) [any_failed] ; beqz a0 ; li s2,3 ;
     (+ 0x65b4) li a1,81 ; ld a0,40(s1) ; jal __asan_set_shadow_f8 (ASpKitX.setshA_spec) ; lui a0,[a1115] ;
     addw a0,a0,1550 [the retired magic [a1115]] ; ld a1,48(s1) ; sd a0,0(a1) ; ld a0,56(s1) ; beqz a0 (a fake
     frame: not taken) ; li a1,1568 ; jal __asan_stack_free_5 (ASpKitX.sfreeA_spec) ; j ; mv a0,s2 ; add sp,s0,-704 ;
     ld ra,696(sp) .. ld s11,600(sp) ; add sp,sp,704 ; ret.
   WHAT DIFFERS FROM THE PATCHED WALK: the flag words at s1 + 248 / + 256 (patched 104 / 112); the three frame
   words at s1 + 40 (V's shadow address = the frame's shadow + 60, the frame twice; patched s1 + 64, + 4);
   stack_free's size argument 1568; the frame is 704 bytes (`add sp,s0,-704`), so the saves sit at SPE - 104 as
   before; the register file (the return value in s2; s3, s4 pass through). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeSF6a AsanSetShF6a FrameFreeOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_tr_J ASpKitX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation FKBo c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)).
Local Notation fflag := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag.

Definition A_TR_XE0 : Z := AddrA.f_target_run + 0x6310.
Definition A_TR_X1 : Z := AddrA.f_target_run + 0x6320.   (* r2 (           ): the [li a1,81] after the return value *)
Definition A_TR_XMAGIC : Z := 1172321806.   (* the ASan retired-frame magic (lui + addw 1550 at target_run+0x632c), in decimal *)

(** r2 (           ): A_tr_J.lregs0 (the r2 loop file: s5 1, s6 SHB, s7 shadow_of FB, s8 FB + 160, s9 V + 576, s10 V,
    s11 V + 192, over the fake frame base FB) with s2 = the return value *)
Definition xregs (GP SPE S1 V FB RV : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (Z_to_bv 64 S1) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 S1) x10 x11 x12 x13 x14 x15
      x16 x17 (Z_to_bv 64 RV) x19 x20 (Z_to_bv 64 1) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 (FB + 160))
      (Z_to_bv 64 (V + 576)) (Z_to_bv 64 V) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31.

(** what the return writes: V's shadow, the frame header's first word, then stack_free's slot flag, frame shadow, stack
    window below sp and that window's shadow *)
Definition x_ws (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (SHV FRA SP : Z) : list (Z * Z) :=
  [(SHV, SHV + 81); (FRA, FRA + 8); (fflag L 5 FRA, fflag L 5 FRA + 1); (shadow_of FRA, shadow_of FRA + 256);
   (SP - 4096, SP); (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))].

Section TrX.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis SFREE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameFreeOccA.stack_free_occ6a AHEAPa 5.

  Lemma A_tr_X1 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB RV SHV FRA : Z)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock) (hdr : word) (sv : svregs)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
    (* the frame, and the bounds the transports read *)
    ATOP + 4096 + 4096 <= S1 -> S1 + 704 <= SPE -> SPE <= S1 + 720 -> SPE <= 2^47 ->
    S1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    0 <= fflag L 5 FRA -> fflag L 5 FRA + 1 <= FRA -> FRA mod 32 = 0 -> FRA + 2048 <= S1 - 4096 ->
    SHV = shadow_of FRA + 60 -> 0 <= shadow_of FRA -> shadow_of FRA + 256 <= shadow_of (S1 - 4096) ->
    (* the frame lies below the shadow (low memory) or above all of the stack's shadow (high memory) *)
    (FRA + 2048 <= shadow_of FRA \/ shadow_of S1 <= FRA) ->
    shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= shadow_of S1 -> shadow_of S1 + 1 <= S1 - 4096 ->
    (* the cells *)
    rw_cells psegs m (S1 + 40) [C8 (Z_to_bv 64 SHV); C8 (Z_to_bv 64 FRA); C8 (Z_to_bv 64 FRA)] ->
    rw_cells psegs m FRA [C8 hdr] ->
    rw_cells psegs m (FRA + 2040) [C8 (Z_to_bv 64 (fflag L 5 FRA))] ->
    rw_cells psegs m (SPE - 104) (sv_cells sv) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m SHV 81 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m -> mem_inv psegs m ->
    AHEAPa L RNG st (LB ++ [FKBo 5 FRA]) m ->
    stk_shz0 psegs m S1 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    (* the footprint *)
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG SHV 81 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    rng RNG (S1 - 4096) 4096 -> rng RNG S1 672 -> rng RNG FRA 2048 -> rng RNG (SPE - 104) 104 ->
    (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch (x_ws L SHV FRA S1) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk_shz0 psegs m' S1 4096 ->
       AHEAPa L RNG st LB m' ->
       u8ro psegs m' (shadow_of FRA) (repeat (Z_to_bv 8 245) (Z.to_nat 256)) ->
       rw_cells psegs m' FRA [C8 (Z_to_bv 64 A_TR_XMAGIC)] ->
       ExecF.evtF psegs RNG Q
         (MS (mkR (sv1 sv) (Z_to_bv 64 SPE) (Z_to_bv 64 GP) (Z_to_bv 64 RATP_A) t0 t1 t2 (sv8 sv) (sv9 sv) (Z_to_bv 64 RV)
                  a1 a2 a3 a4 a5 a6 a7 (sv18 sv) (sv19 sv) (sv20 sv) (sv21 sv) (sv22 sv) (sv23 sv) (sv24 sv) (sv25 sv)
                  (sv26 sv) (sv27 sv) t3 t4 t5 t6)
             F (ret_pc (sv1 sv)) fc None m' (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (xregs GP SPE S1 V FB RV x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_X1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AS1 SPE1 SPE2 SPE3 STOP FL0 FL1 FR64 FRH ESHV SH0 SHB1 SHD SSW SSB SL HD FLC SAV MP RTM MI HP SZS MAPS
      RIMG RSV RFK RSTK RSL RFR RSAV K.
    unfold xregs, A_TR_X1 in *.
    pose proof (@ATOP_lo rc) as AL.
    unfold stk_shz0, shz0 in SZS.
    destruct sv as [s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1]. cbn [sv1 sv8 sv9 sv18 sv19 sv20 sv21 sv22 sv23 sv24
      sv25 sv26 sv27] in *. unfold sv_cells, saves_cells in SAV. cbn [sv1 sv8 sv9 sv18 sv19 sv20 sv21 sv22 sv23 sv24 sv25 sv26 sv27] in SAV.
    (* the loads address the saves from sp = SPE + -704: state their base in the same + form *)
    replace (SPE - 104) with (SPE + -104) in SAV by lia.
    pose proof (munch_refl (x_ws L SHV FRA S1) m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(SHV, SHV + 81); (FRA, FRA + 8)] m) as MUs.
    unfold x_ws in MU.
    (* li a1,81 ; ld a0,40(s1) ; jal __asan_set_shadow_f8 *)
    zstep. zstep. zstep.
    call (setshA_spec _ _ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanSetShF6a.set_shadow_f8_run6aF RNG
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ SHV 81).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MP
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset _ => exact RTM
         | |- mem_inv _ _ => exact MI
         | |- rng _ _ _ => first [exact RIMG| exact RSV]
         | |- ExecF.evtF _ _ _ _ => idtac
         | |- ?G => first [ lia | (idtac "UNSOLVED-F8" G; fail 1) ]
         end.
    (* lui a0 ; addw a0 = [a1115] ; ld a1,48(s1) ; sd a0,0(a1) ; ld a0,56(s1) ; beqz a0 (a fake frame: not taken) *)
    assert (HNS : Z.of_nat (length (repeat (Z_to_bv 8 0) (nshz (S1 - 4096) 4096))) = Z.of_nat (nshz (S1 - 4096) 4096))
      by (rewrite repeat_length; reflexivity).
    zstep. zstep. zstep. zstep. zstep. zstep.
    brF_f KB.
    (* li a1,1568 ; jal __asan_stack_free_5 *)
    zstep. zstep.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (HPk : AHEAPa L RNG st (LB ++ [FKBo 5 FRA]) mk);
      [ eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MUs| exact WM|];
        apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd];
        [ right; right; right; right; exists 5, FRA, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5);
          split; [apply in_or_app; right; left; reflexivity|];
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048;
          rewrite ESHV; unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia
        | left; right; right; exists 5, FRA, (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5);
          split; [apply in_or_app; right; left; reflexivity|];
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048; lia ]
      | ];
      assert (MAPk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mk (S1 - 4096) 4096)
        by (intros xx Hxx; rewrite MUs; [apply MAPS; exact Hxx| cbn [outside]; repeat split; try exact I; lia])
    end.
    clear MUs.
    call (sfreeA_spec AI SFREE RNG L st LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 FRA).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- AHEAPa _ _ _ _ _ => exact HPk
         | |- mem_inv _ _ => eassumption
         | |- rw_cells _ _ _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => unfold stk_shz0, shz0; eassumption
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => exact MAPk
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng _ _ => exact RFK
         | |- rng _ _ _ => first [exact RIMG| exact RSTK]
         | |- ExecF.evtF _ _ _ _ => idtac
         | |- ?G => first [ lia | (idtac "UNSOLVED-SF" G; fail 1) ]
         end.
    (* j ; mv a0,s2 ; add sp,s0,-704 ; the 13 loads ; add sp,sp,704 ; ret *)
    zstep. zstep. zstep.
    do 13 zstep.
    zstep. zstep.
    eapply K; try eassumption.
    all: lazymatch goal with
         | |- stk_shz0 _ _ _ _ => unfold stk_shz0, shz0; eassumption
         | |- ?G => idtac "UNSOLVED-K" G
         end.
  Qed.

  (** r2 (           ): from target_run+0x6310, BRANCH-FREE: a0 = any_failed (the ONE flag word, s1 + 256; r2 has no status
      word), s2 = (seqz a0 - 1) & 3 = any_failed ? 3 : 0 (11-15: ld s2 = status @256, ld a0 = any_failed @248, beqz, li s2,3) *)
  Lemma A_tr_X : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB : Z) (af : bool)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    rw_cells psegs m (S1 + 256) [C8 (Z_to_bv 64 (if af then 1 else 0))] -> rng RNG S1 672 ->
    (forall y10 : word,
       ExecF.evtF psegs RNG Q (MS (xregs GP SPE S1 V FB (if af then 3 else 0) x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x19 x20
                                         x28 x29 x30 x31)
                                 F (Z_to_bv 64 A_TR_X1) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                                       x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_XE0) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SL RSL K. unfold lregs0, xregs, A_TR_XE0, A_TR_X1 in *.
    (* ld a0,256(s1) ; seqz a0,a0 ; addi a0,a0,-1 ; andi s2,a0,3 *)
    (* after the four steps the register file is zstep's tree; s2 is the closed (seqz - 1) & 3 of the flag: compute it,
       then K (its mkR unfolds to the same tree) *)
    destruct af; zstep; zstep; zstep; zstep;
      lazymatch goal with |- context [Z.land (Z.land ?e 18446744073709551615) 3] =>
        let w := eval vm_compute in (Z.land (Z.land e 18446744073709551615) 3) in
        change (Z.land (Z.land e 18446744073709551615) 3) with w end;
      first [ eapply K | (unfold mkR in K; eapply K) ].
  Qed.
End TrX.

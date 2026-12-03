(*                        (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_S11_X_walk; AU_S11_X_proof.v's walk):
   the MACHINE WALK of AU_S11_X (api r2          ASAN+UBSAN pin             82286177, lps         ):
   target_run+0x3d64 .. ret, 36 instructions (            dis/au_tail.dis). Port of the 11-15 ASan+UBSan walk
                                                                   (A_tr_X1 l.54-164, A_tr_X l.167-183), the same steps with the r2
   values: frame 640 (11-15 512; s1 = (SPE - 640) & -32); slots s1+32 = F, s1+40 = V's shadow, s1+48 = the stack_malloc result,
   s1+240 = any_failed (11-15 +80/+88/+96, +104); V = F + 480 so V's shadow = shadow_of F + 60 (11-15 + 4); stack_free size 1568
   (11-15 1120); r2 has no status word: s2 = (seqz any_failed - 1) & 3 with no branch (11-15 branched on a status slot); the
   stack path (+0x3da4, __asan_set_shadow_00) is the not-taken side of [beqz a0] (the fake frame is live). The two callees are the
   AU sites                                 / sfreeA_spec_r2 (this file's Section Hypotheses; the 11-15 walk called
   ASpKitX.setshA_spec / sfreeA_spec). Registers the walk neither reads nor writes are generic. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require setshA_spec_r2 sfreeA_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation FKBo c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).
Local Notation fflag := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag.

Definition AU_TR_X : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x3d64)).
Definition AU_TR_X1 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x3d74)).

(** the return value: no status word on r2 *)
Definition xretA (af : bool) : Z := if af then 3 else 0.

(** what the return writes (11-15 A_tr_X.x_ws): V's shadow, the frame header's first word, then stack_free's slot flag, the
    frame's shadow, the stack window below sp and that window's shadow *)
Definition x_ws (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (SHV FRA SP : Z) : list (Z * Z) :=
  [(SHV, SHV + 81); (FRA, FRA + 8); (fflag L 5 FRA, fflag L 5 FRA + 1); (shadow_of FRA, shadow_of FRA + 256);
   (SP - 4096, SP); (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))].

Section TrX.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** the two callees (AU sites,     ;            's word       ) *)
  Hypothesis setshA_spec_r2 : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.setshA_spec_r2.setshA_f8_r2_stmt rc.
  Hypothesis sfreeA_spec_r2 : @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.sfreeA_spec_r2.sfreeA_spec_r2_stmt rc AI.

  (** from target_run+0x3d74 (s2 = the return value) to ret: 11-15 A_tr_X1 *)
  Lemma tr_X1_au : forall (RNG : footprint) (Q : machine_state -> Prop) (SP SPE RV SHV FRA : Z)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (hdr : word)
      (sv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.svregs)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (* the frame, and the bounds the transports read *)
    ATOP + 4096 + 4096 <= SP -> SP + 640 <= SPE -> SPE <= SP + 671 -> SPE <= 2^47 ->
    SP <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    0 <= fflag L 5 FRA -> fflag L 5 FRA + 1 <= FRA -> FRA mod 32 = 0 -> FRA + 2048 <= SP - 4096 ->
    SHV = shadow_of FRA + 60 -> 0 <= shadow_of FRA -> shadow_of FRA + 256 <= shadow_of (SP - 4096) ->
    (FRA + 2048 <= shadow_of FRA \/ shadow_of SP <= FRA) ->
    shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096) <= shadow_of SP -> shadow_of SP + 1 <= SP - 4096 ->
    (* the cells *)
    rw_cells psegs m (SP + 32) [C8 (Z_to_bv 64 FRA); C8 (Z_to_bv 64 SHV); C8 (Z_to_bv 64 FRA)] ->
    rw_cells psegs m FRA [C8 hdr] ->
    rw_cells psegs m (FRA + 2040) [C8 (Z_to_bv 64 (fflag L 5 FRA))] ->
    rw_cells psegs m (SPE - 104) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv_cells sv) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m SHV 81 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset m -> mem_inv psegs m ->
    AHEAPa L RNG st (LB ++ [FKBo 5 FRA]) m ->
    stk_shz0 psegs m SP 4096 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (SP - 4096) 4096 ->
    (* the footprint *)
    rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    rng RNG SHV 81 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    rng RNG (SP - 4096) 4096 -> rng RNG (SP + 32) 24 -> rng RNG FRA 2048 -> rng RNG (SPE - 104) 104 ->
    (forall (m' : word -> option byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch (x_ws L SHV FRA SP) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk_shz0 psegs m' SP 4096 ->
       AHEAPa L RNG st LB m' ->
       u8ro psegs m' (shadow_of FRA) (repeat (Z_to_bv 8 245) (Z.to_nat 256)) ->
       rw_cells psegs m' FRA [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_RETIRED)] ->
       evtF psegs RNG Q
         (MS (mkR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 sv) (Z_to_bv 64 SPE) x3 x4 t0 t1 t2
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv8 sv) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv9 sv) (Z_to_bv 64 RV)
                  a1 a2 a3 a4 a5 a6 a7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv18 sv) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv19 sv)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv20 sv) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv21 sv)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv22 sv) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv23 sv)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv24 sv) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv25 sv)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv26 sv) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv27 sv) t3 t4 t5 t6)
             F (ret_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 sv)) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 SP) x10 x11 x12 x13 x14 x15 x16 x17
                              (Z_to_bv 64 RV) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 AU_TR_X1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AS1 SPE1 SPE2 SPE3 STOP FL0 FL1 FR64 FB ESHV SH0 SHB1 SHD SSW SSB SL HD FLC SAV MP RTM MI HP SZS MAPS
      RIMG RSV RFK RSTK RSL RFR RSAV K.
    unfold AU_TR_X1 in *.
    pose proof (@ATOP_lo rc) as AL.
    unfold stk_shz0, shz0 in SZS.
    destruct sv as [s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1].
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv8
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv9 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv18
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv19 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv20
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv21 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv22
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv23 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv24
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv25 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv26
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv27] in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv_cells, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpFrame.saves_cells in SAV.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv8
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv9 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv18
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv19 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv20
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv21 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv22
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv23 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv24
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv25 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv26
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.PSpInv.sv27] in SAV.
    (* the loads address the saves from sp = SPE + -640: state their base in the same + form *)
    replace (SPE - 104) with (SPE + -104) in SAV by lia.
    pose proof (munch_refl (x_ws L SHV FRA SP) m) as MU. pose proof (wmono_refl psegs m) as WM.
    pose proof (munch_refl [(SHV, SHV + 81); (FRA, FRA + 8)] m) as MUs.
    unfold x_ws in MU.
    (* li a1,81 ; ld a0,40(s1) ; jal __asan_set_shadow_f8 *)
    zstep. zstep. zstep.
    call (setshA_spec_r2 RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ SHV 81).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped _ _ _ => exact MP
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset _ => exact RTM
         | |- mem_inv _ _ => exact MI
         | |- rng _ _ _ => first [exact RIMG| exact RSV]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ lia | (idtac "UNSOLVED-F8" G; fail 1) ]
         end.
    (* lui a0 ; addw a0 = A_TR_RETIRED ; ld a1,32(s1) ; sd a0,0(a1) ; ld a0,48(s1) ; beqz a0 (a fake frame: not taken) *)
    assert (HNS : Z.of_nat (length (repeat (Z_to_bv 8 0) (nshz (SP - 4096) 4096))) = Z.of_nat (nshz (SP - 4096) 4096))
      by (rewrite repeat_length; reflexivity).
    zstep. zstep. zstep. zstep. zstep. zstep.
    brF_f KB.
    (* li a1,1568 ; jal __asan_stack_free_5 *)
    zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (HPk : AHEAPa L RNG st (LB ++ [FKBo 5 FRA]) mk);
      [ eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MUs| exact WM|];
        apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd];
        [ right; right; right; right; exists 5, FRA, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5);
          split; [apply in_or_app; right; left; reflexivity|];
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048;
          rewrite ESHV; unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia
        | left; right; right; exists 5, FRA, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5);
          split; [apply in_or_app; right; left; reflexivity|];
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 5) with 2048; lia ]
      | ];
      assert (MAPk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mk (SP - 4096) 4096)
        by (intros xx Hxx; rewrite MUs; [apply MAPS; exact Hxx| cbn [outside]; repeat split; try exact I; lia])
    end.
    clear MUs.
    call (sfreeA_spec_r2 RNG L st LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ SP FRA).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- AHEAPa _ _ _ _ _ => exact HPk
         | |- mem_inv _ _ => eassumption
         | |- rw_cells _ _ _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => unfold stk_shz0, shz0; eassumption
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped _ _ _ => exact MAPk
         | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng _ _ => exact RFK
         | |- rng _ _ _ => first [exact RIMG| exact RSTK]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ lia | (idtac "UNSOLVED-SF" G; fail 1) ]
         end.
    (* j ; mv a0,s2 ; add sp,s0,-640 ; the 13 loads ; add sp,sp,640 ; ret *)
    zstep. zstep. zstep.
    do 13 zstep.
    zstep. zstep.
    eapply K; try eassumption.
    all: lazymatch goal with
         | |- stk_shz0 _ _ _ _ => unfold stk_shz0, shz0; eassumption
         | |- ?G => idtac "UNSOLVED-K" G
         end.
  Qed.

  (** from target_run+0x3d64: [ld a0,240(s1)] any_failed ; [seqz] ; [add -1] ; [and s2,a0,3]: s2 = any_failed ? 3 : 0 (no branch;
      the 11-15 A_tr_X branched on a status slot) *)
  Lemma tr_X0_au : forall (RNG : footprint) (Q : machine_state -> Prop) (SP SPE : Z) (af : bool)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (SP + 240) [C8 (Z_to_bv 64 (if af then 1 else 0))] -> rng RNG (SP + 240) 8 ->
    (forall (y10 y18 : word), y18 = Z_to_bv 64 (xretA af) ->
       evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 SP) y10 x11 x12 x13 x14 x15 x16 x17
                                 y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (Z_to_bv 64 AU_TR_X1) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 SPE) (Z_to_bv 64 SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (Z_to_bv 64 AU_TR_X) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SL RSL K. unfold AU_TR_X, AU_TR_X1 in *.
    destruct af.
    - zstep. zstep. zstep. zstep. apply K. unfold xretA. first [reflexivity | apply bv_eq; vm_compute; reflexivity].
    - zstep. zstep. zstep. zstep. apply K. unfold xretA. first [reflexivity | apply bv_eq; vm_compute; reflexivity].
  Qed.
End TrX.

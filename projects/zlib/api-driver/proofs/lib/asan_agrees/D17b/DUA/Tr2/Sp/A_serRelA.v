(*                        (                , for           ):                            , NEW in the r2 edition of the
   bundle. dsl_serialize's shared epilogue (f_dsl_serialize + 0x7cc .. ret, the cut's TAIL), over both frames r2 can hand
   it: the class-1 fake frame (ser_rel_fakeA) and the real-stack fallback (ser_rel_realA). Statements:                    
   11-15 kept its one-branch ser_relA in A_serEntA (class 0, 64 bytes, frame 192); the r2 A_serEntA (        , published)
   holds the entry pieces, so the epilogue is its own text. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_armexitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_serEntA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_SER_REL : Z := (addr! (AddrA.f_dsl_serialize + 0x7cc)).   (** the shared epilogue *)

Section SerRelA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.

  (* a branch condition over literals, by computation *)
  Local Ltac ser_brc v :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with v by (vm_compute; reflexivity)
    end.

  (** + 0x7cc -> ret, the fake frame (s2 = s11 = F, class 1): the retired magic at F, f5 over F's 16 shadow bytes, the
      slot flag's byte := 0, the 13 restores, sp = SP0; the fake block released (FREL) *)
  Lemma ser_rel_fakeA : forall (Q : machine_state -> Prop) (RNG : footprint) L st LB (m : word -> option byte)
      (SP0 F : Z) (hdr : word) (fv b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : byte)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    let FL := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 1 F in
    0 < F -> F mod 64 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1) ->
    ATOP + 4096 <= SP0 - 160 -> SP0 <= 2^47 ->
    AddrA.img_hi <= FL -> (FL + 1 <= F \/ F + 128 <= FL) -> (FL + 1 <= shadow_of F \/ shadow_of F + 16 <= FL) ->
    FL + 1 <= SP0 - 160 ->
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 1) F
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1) :: LB) m ->
    rw_cells psegs m F [C8 hdr] ->
    rw_cells psegs m (F + 120) [C8 (Z_to_bv 64 FL)] ->
    rw_cells psegs m FL [C1 fv] ->
    rw_cells psegs m (shadow_of F) [C1 b0; C1 b1; C1 b2; C1 b3; C1 b4; C1 b5; C1 b6; C1 b7;
                                    C1 b8; C1 b9; C1 b10; C1 b11; C1 b12; C1 b13; C1 b14; C1 b15] ->
    rw_cells psegs m (SP0 + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    mem_inv psegs m ->
    rng RNG F 128 -> rng RNG (shadow_of F) 16 -> rng RNG FL 1 -> rng RNG (SP0 - 160) 160 ->
    (forall (m' : word -> option byte) (a1 : word),
       munch [(F, F + 8); (shadow_of F, shadow_of F + 16); (FL, FL + 1)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> mem_inv psegs m' -> AHEAPa L RNG st LB m' ->
       Q (MS (mkR x1 (Z_to_bv 64 SP0) x3 x4 y5 y6 y7 x8 x9 y10 a1 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             FR (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 y2 x3 x4 y5 y6 y7 (Z_to_bv 64 SP0) y9 y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 F) y19 y20 y21 y22 y23 y24 y25 (Z_to_bv 64 (shadow_of F)) (Z_to_bv 64 F) y28 y29 y30 y31)
          FR (Z_to_bv 64 A_SER_REL) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG L st LB m SP0 F hdr fv b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
           x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 FR fc FL
           FP F64 ABK SPA SPH FLI FLF FLSH FLS HP HDR FLP FLC SHC SAV MI RF RSH RFL RSV K.
    unfold A_SER_REL, ser_saves in *.
    (* F, its shadow and the frame apart: the fake region lies below ATOP, above the image *)
    assert (SBR : AddrA.img_hi <= shadow_of F /\ shadow_of F + 16 <= SP0 - 160 /\
                  (shadow_of F + 16 <= F \/ F + 128 <= shadow_of F) /\ AddrA.img_hi <= F /\ F + 128 <= SP0 - 160).
    { pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in ABK.
      change (2 ^ (6 + 1)) with 128 in ABK.
      unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - ABK FP SPA SPH AL AH. Z.div_mod_to_equations. lia. }
    assert (NZ : bv_eqb (Z_to_bv 64 F) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; lia. }
    remember (shadow_of F) as SHF eqn:HSHF.
    pose proof (munch_refl [(F, F + 8); (SHF, SHF + 16); (FL, FL + 1)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* lui ; addw : the retired magic ; sd a1,0(s11) ; beqz s2 (not taken) ; li a1,-11 *)
    zstep. zstep. zstep. zstep. rewrite NZ. zstep.
    replace (Z_to_bv 64 (-11)) with (Z_to_bv 64 18446744073709551605) by (apply Z_to_bv_eqm; reflexivity).
    (* f5 over the 16 shadow bytes: 4 .. 7, 0 .. 3, 12 .. 15, 8 .. 11 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* ld a1,120(s2) ; sb zero,0(a1) ; j *)
    zstep. zstep. zstep.
    (* add sp,s0,-160 ; the 13 loads ; add sp,sp,160 ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    subst SHF.
    replace (SP0 + -160 + 160) with SP0 in * by lia.
    lazymatch goal with M : munch [(F, F + 8); _; (FL, FL + 1)] m ?mf |- _ =>
      assert (GRf : forall x, m x <> None -> mf x <> None);
      [ intros x Hx; destruct (A_armexitA.outside_decA [(F, F + 8); (shadow_of F, shadow_of F + 16); (FL, FL + 1)]
                                 (bv_unsigned x)) as [O|(l & h & IN & R)];
        [ rewrite (M x O); exact Hx
        | cbn in IN; destruct IN as [E|[E|[E|[]]]]; injection E as <- <-;
          [ lazymatch goal with C : rw_cells psegs mf F _ |- _ =>
              eapply (A_armexitA.cells_someA mf F); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegs mf (shadow_of F) _ |- _ =>
              eapply (A_armexitA.cells_someA mf (shadow_of F)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end
          | lazymatch goal with C : rw_cells psegs mf FL _ |- _ =>
              eapply (A_armexitA.cells_someA mf FL); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end ] ] |];
      assert (FLV : mf (Z_to_bv 64 FL) = Some (Z_to_bv 8 0));
      [ lazymatch goal with C : rw_cells psegs mf FL [C1 ?v] |- _ =>
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ C) as (_ & _ & HB) end;
        specialize (HB 0%nat ltac:(cbn; lia)); cbn in HB; rewrite Z.add_0_r in HB;
        rewrite ref_mrd_overlay in HB by (rewrite Mem.wa_unsigned by lia; lia); exact HB |];
      eapply (K mf); [exact M| exact GRf| assumption|];
      eapply FREL; [exact HP| | exact GRf| exact FLV];
      intros x Hx; apply M; cbn [outside]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in Hx;
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges] in Hx; repeat split; try exact I; lia
    end.
  Qed.

  (** + 0x7cc -> ret, the real frame (s2 = 0, s11 = L0 on the stack): the retired magic at L0, the 12 locals' shadow
      bytes := 0 (handed back), the 13 restores, sp = SP0; the heap kept (AI_frame: the stack and its shadow are client
      ranges) *)
  Lemma ser_rel_realA : forall (Q : machine_state -> Prop) (RNG : footprint) L st LB (m : word -> option byte)
      (SP0 L0 : Z) (hdr : word) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : byte)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    ATOP + 4096 <= L0 -> L0 mod 32 = 0 -> L0 + 96 <= SP0 - 160 -> SP0 <= 2^47 ->
    AHEAPa L RNG st LB m ->
    rw_cells psegs m L0 [C8 hdr] ->
    rw_cells psegs m (shadow_of L0) [C1 b0; C1 b1; C1 b2; C1 b3; C1 b4; C1 b5; C1 b6; C1 b7; C1 b8; C1 b9; C1 b10; C1 b11] ->
    rw_cells psegs m (SP0 + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    mem_inv psegs m ->
    rng RNG L0 8 -> rng RNG (shadow_of L0) 12 -> rng RNG (SP0 - 160) 160 ->
    (forall (m' : word -> option byte) (a1 : word),
       munch [(L0, L0 + 8); (shadow_of L0, shadow_of L0 + 12)] m m' ->
       (forall x, m x <> None -> m' x <> None) -> mem_inv psegs m' -> AHEAPa L RNG st LB m' ->
       rw_cells psegs m' (shadow_of L0) (repeat (C1 (Z_to_bv 8 0)) 12) ->
       Q (MS (mkR x1 (Z_to_bv 64 SP0) x3 x4 y5 y6 y7 x8 x9 y10 a1 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             FR (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 y2 x3 x4 y5 y6 y7 (Z_to_bv 64 SP0) y9 y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 0) y19 y20 y21 y22 y23 y24 y25 (Z_to_bv 64 (shadow_of L0)) (Z_to_bv 64 L0) y28 y29 y30 y31)
          FR (Z_to_bv 64 A_SER_REL) fc None m (seg_rom psegs)).
  Proof.
    intros Q RNG L st LB m SP0 L0 hdr b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
           x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           y1 y2 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 FR fc
           LA L32 LS SPH HP HDR SHC SAV MI RL RSH RSV K.
    unfold A_SER_REL, ser_saves in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* the locals' shadow: above the image, below the locals (the stack is far above the shadow base) *)
    assert (SBR : AddrA.img_hi <= shadow_of L0 /\ shadow_of L0 + 12 <= L0 /\
                  8 * (shadow_of L0 - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF) = L0).
    { unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. clear - LA L32 LS SPH AL AH. Z.div_mod_to_equations. lia. }
    remember (shadow_of L0) as SHL eqn:HSHL.
    pose proof (munch_refl [(L0, L0 + 8); (SHL, SHL + 12)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* lui ; addw : the retired magic ; sd a1,0(s11) ; beqz s2 (taken) *)
    zstep. zstep. zstep. zstep. ser_brc true.
    (* the 12 locals' shadow bytes := 0: 4 .. 7, 0 .. 3, 8 .. 11 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* add sp,s0,-160 ; the 13 loads ; add sp,sp,160 ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evtF_done.
    replace (SP0 + -160 + 160) with SP0 in * by lia.
    destruct SBR as (SB1 & SB2 & SB3).
    (* the heap: the locals' word is thread stack, their shadow the shadow of thread stack, both client ranges *)
    assert (HA' : AHEAPa L RNG st LB m0).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m0
                [(L0, L0 + 8); (SHL, SHL + 12)] HP MU WM _).
      constructor; [|constructor; [|constructor]]; cbn [fst snd].
      - left. left. split; lia.
      - right. right. left. try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in *. split; lia. }
    assert (GRf : forall x, m x <> None -> m0 x <> None).
    { intros x Hx. destruct (A_armexitA.outside_decA [(L0, L0 + 8); (SHL, SHL + 12)] (bv_unsigned x)) as [O|(l & h & IN & R)].
      - rewrite (MU x O); exact Hx.
      - cbn in IN; destruct IN as [E|[E|[]]]; injection E as <- <-.
        + eapply (A_armexitA.cells_someA m0 L0); [exact HDR| lia| cbn [cells_size csize Nat.add]; lia].
        + eapply (A_armexitA.cells_someA m0 SHL); [exact SHC| lia| cbn [cells_size csize Nat.add]; lia]. }
    subst SHL.
    eapply K; [exact MU| exact GRf| exact MI| exact HA'| cbn [repeat]; exact SHC].
  Qed.
End SerRelA.

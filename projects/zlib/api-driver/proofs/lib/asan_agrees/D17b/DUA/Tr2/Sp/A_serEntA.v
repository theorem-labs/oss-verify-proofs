(*                        (                , for           ): D17b/DUA/Tr2/Sp/A_serEntA.v, r2 EDITION. NOT a relabel port:
   r2's ASan dsl_serialize is a different function (632 instructions; 11-15: 1635; frame 160 bytes, 11-15 192;
   __asan_stack_malloc_1 (96), 11-15 _0 (64)). The cut                                            (           APPROVED
         ) and these statements (                  , APPROVED       ; HSM1       ) restate the 11-15 text's ENT pieces over
   the r2 code, keeping its proof scheme where the code agrees (        D17b/DUA/Sp/A_serEntA.v, replay 0):
   - ser_entryA: + 0x0 .. __asan_stack_malloc_1 -> + 0x7c. HSM1 : D6A/FrameOccAnyA.stack_malloc_any6a AHEAPa 1 (both
     outcomes, no free-slot premise: r2's actx_okA has no class-1 slot) replaces 11-15's HSM0 (FrameOccA, class 0, with
     sm_free); the 160-byte frame (zero at SP0 - 160, 48 junk bytes at SP0 - 152, the saves at SP0 - 104 as in 11-15),
     SPF = (SP0 - 160) & -32; s3 / s4 / s5 / s6 := a3 / a1 / a0 / a2, s7 := the shadow base (11-15: s7 = a2, s11 = SHB). *)
(*       's 11-15 header (abridged): dsl_serialize's entry, setup, shared epilogue and dispatch as the original image
   compiles them; the twin of       's A_dnoteA.dn_entryA for dsl_serialize's frame. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a Callee6a CalleeF6a FrameA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccAnyA.   (*              HSM1's statement *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_entryA A_armexitA A_minvA A_dnoteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA EntryKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_vnvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_SER : Z := AddrA.f_dsl_serialize.
Definition A_SER_SMRET : Z := (addr! (AddrA.f_dsl_serialize + 0x7c)).  (** after [jal __asan_stack_malloc_1] *)
Definition A_SER_JOIN : Z := (addr! (AddrA.f_dsl_serialize + 0xac)).   (** the two stack-malloc branches join *)

(** the saved registers at SP0 - 104 (s11 .. s0, ra): as 11-15 *)
Definition ser_saves (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** outside the entry's window: outside stack_malloc_1's ranges and outside the carved real frame (11-15's, 192 -> 160) *)
Lemma ser_entW_out : forall L lo SP0 SPF x, 0 <= lo -> lo + 4096 <= SPF -> SPF + 160 <= SP0 -> SP0 <= 2^47 ->
  outside (vnv_entW L lo SP0) x ->
  ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++
       stk_out SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK) x
  /\ outside [(SP0 + -160, SP0)] x.
Proof.
  intros L lo SP0 SPF x L0 LS FS SH O. unfold vnv_entW in O. cbn [outside] in O. destruct O as (O1 & O2 & O3 & O4 & _).
  split; [| cbn [outside]; split; [lia| exact I]].
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK.
  assert (S1 : shadow_of lo <= shadow_of (SPF - 4096)) by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
  assert (S2 : shadow_of (SPF - 4096) + Z.of_nat (nshz (SPF - 4096) 4096) <= shadow_of SP0).
  { rewrite A_minvA.nshz_val by lia. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    Z.div_mod_to_equations. lia. }
  intros [H|[H|[H|[H|[]]]]]; cbn [fst snd] in H; lia.
Qed.

Section SerShz.
  Context {rc : runConstT}.

  (** the stack's zero shadow over [SP0 - W, SP0) after the entry (11-15's, the 160-byte frame) *)
  Lemma ser_shz0_back : forall L (m m0 m' : word -> option byte) lo SP0 SPF W,
    ATOP <= lo -> lo + W <= SP0 -> SP0 - W + 4096 < SPF -> (SP0 - W) mod 32 = 0 -> SP0 mod 16 = 0 -> SPF mod 32 = 0 ->
    SPF + 160 <= SP0 -> SP0 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
    stk_shz0 psegs m SP0 W -> munch [(SP0 + -160, SP0)] m m0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++
       stk_out SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK) m0 m' ->
    stk_shz0 psegs m' SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK ->
    stk_shz0 psegs m' SP0 W.
  Proof.
    intros L m m0 m' lo SP0 SPF W LOA LOW WS W32 SP16 SF32 SFB SPH FKR SZ MU AGO SZ'.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in FKR.
    assert (PIECE : forall P len, SP0 - W <= P -> P + len <= SP0 -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
                      (P + len <= SPF - 4096 \/ SPF <= P) ->
                      shz0 psegs m P len -> shz0 psegs m' P len).
    { intros P len P1 P2 P8 L8 L0 PS H. unfold shz0, u8ro in *.
      eapply bytes_at_agree; [eapply bytes_at_munch; [exact H| exact MU|] | exact AGO |].
      - intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros i Hi. rewrite repeat_length in Hi. clear H MU AGO SZ SZ'.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ.
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
        change (2 ^ 3) with 8 in *.
        intros [H1|[H1|[H1|[H1|[]]]]]; cbn [fst snd] in H1; Z.div_mod_to_equations; lia. }
    assert (A1 : shz0 psegs m' (SP0 - W) (SPF - 4096 - (SP0 - W))).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegs m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    assert (A3 : shz0 psegs m' SPF (SP0 - SPF)).
    { apply PIECE; try (solve [lia | Z.div_mod_to_equations; lia]).
      apply (shz0_sub psegs m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
    replace (SPF - 4096) with (SP0 - W + (SPF - 4096 - (SP0 - W))) in SZ' by lia.
    pose proof (shz0_app psegs m' (SP0 - W) (SPF - 4096 - (SP0 - W)) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A1 SZ') as A12.
    replace SPF with (SP0 - W + (SPF - 4096 - (SP0 - W) + 4096)) in A3 at 1 by lia.
    pose proof (shz0_app psegs m' (SP0 - W) (SPF - 4096 - (SP0 - W) + 4096) (SP0 - SPF) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) A12 A3) as A123.
    replace (SPF - 4096 - (SP0 - W) + 4096 + (SP0 - SPF)) with W in A123 by lia. exact A123.
  Qed.
End SerShz.

(** the 160-byte frame carved as FRESH pieces sized to the stores (the zero word, the 48-byte gap, the 13 saves), so each
    store of the entry meets one plain [CB 8 b] (11-15: carve_frame 192, one CB split by every store) *)
Lemma ser_carve : forall (m : word -> option byte) lo SP0, stk psegs m lo SP0 -> lo <= SP0 - 160 ->
  stk psegs m lo (SP0 + -160) /\
  exists (b0 jg b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : list byte),
    rw_cells psegs m (SP0 + -160) [CB 8 b0; CB 48 jg; CB 8 b1; CB 8 b2; CB 8 b3; CB 8 b4; CB 8 b5; CB 8 b6; CB 8 b7;
                                   CB 8 b8; CB 8 b9; CB 8 b10; CB 8 b11; CB 8 b12; CB 8 b13].
Proof.
  intros m lo SP0 ST L0.
  destruct (stk_carve psegs m lo SP0 160 ST ltac:(cbn; lia)) as [ST' [junk FR]].
  change (Z.of_nat 160) with 160 in ST', FR. replace (SP0 - 160) with (SP0 + -160) in ST', FR by lia.
  split; [exact ST'|].
  apply (rw_cells_split_CB psegs m (SP0 + -160) [] 160 junk [] [8; 48; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR;
    [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 15 eexists. exact FR.
Qed.

Section SerEntA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** __asan_stack_malloc_1 with both outcomes (                    ; 11-15: HSM0, FrameOccA class 0 with sm_free) *)
  Hypothesis HSM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccAnyA.stack_malloc_any6a AHEAPa 1.

  (** + 0x0 -> __asan_stack_malloc_1 (96) -> + 0x7c, with F = its result (0: no fake frame) *)
  Lemma ser_entryA : forall (Q : machine_state -> Prop) (m : word -> option byte) L RNG st LB (SP0 SPF lo W : Z)
      (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    AddrA.img_hi <= lo -> ATOP <= lo -> lo + W <= SP0 -> 8448 <= W -> (SP0 - W) mod 32 = 0 -> SP0 <= 2^47 -> SP0 mod 16 = 0 ->
    SPF mod 32 = 0 -> SP0 - 176 <= SPF <= SP0 - 160 ->
    stk psegs m lo SP0 -> mem_inv psegs m -> shbase_ok psegs m -> uar_on psegs m ->
    rw_cells psegs m A_entryA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
    AHEAPa L RNG st LB m -> EntryKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
    SP0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
    stk_shz0 psegs m SP0 W ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    (forall (m' : word -> option byte) (F : Z) (jg : list byte)
            (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       munch (vnv_entW L lo SP0) m m' -> (forall x, m x <> None -> m' x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fk_keep LB m m' ->
       mem_inv psegs m' -> stk psegs m' lo SPF ->
       shbase_ok psegs m' -> uar_on psegs m' -> rw_cells psegs m' A_entryA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
       stk_shz0 psegs m' SP0 W ->
       ((F = 0 /\ AHEAPa L RNG st LB m')
        \/ (0 < F /\ F mod 64 = 0
            /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F (F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1)
            /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L <= F
            /\ F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1
                 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ
            /\ AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 1) F
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1) :: LB) m'
            /\ shz0 psegs m' F (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1)
            /\ shw psegs m' F (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1)
            /\ exists (j0 j1 j2 : word) (jk : list byte),
                 rw_cells psegs m' F
                   [C8 j0; C8 j1; C8 j2; CB (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1 - 32)) jk;
                    C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 1 F))])) ->
       rw_cells psegs m' (SP0 + -160) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (SP0 + -152) [CB 48 jg] ->
       rw_cells psegs m' (SP0 + -104) (ser_saves x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       Q (MS (mkR y1 (Z_to_bv 64 SPF) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF) (Z_to_bv 64 F)
                  y11 y12 y13 y14 y15 y16 y17 x18 x13 x11 x10 x12 (Z_to_bv 64 SHB) x24 x25 x26 x27 y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_SER_SMRET) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 SP0) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_SER) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros LOI LOA LOW W0 W32 SPH SP16 SF32 SFB ST MI SHB0 UAR0 UGOT HA LK FKR HTOP SZ RSTK RIMG RFK K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as ST0.
    pose proof SHB0 as [GOT SHV]. pose proof UAR0 as UAR.
    unfold uar_on in UAR. unfold A_SHGOT, A_SHVAR, A_entryA.A_UARGOT, A_UAR in GOT, SHV, UAR, UGOT.
    assert (LO0 : 0 <= lo) by lia.
    unfold A_SER, A_SER_SMRET in *.
    pose proof (munch_refl [(SP0 + -160, SP0)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep.
    destruct (ser_carve m lo SP0 ST ltac:(lia)) as [ST1 (b0 & jg & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & FR)].
    clear ST. rename ST1 into ST.
    (* sd zero; the 13 saves *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* s0 / sp / s1; s3 s6 s4; the two .got loads; the flag; SHB; s5 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* beqz a2 (flag = 1): not taken ; li a0,96 ; jal __asan_stack_malloc_1 *)
    zstep. if_false. zstep. zstep.
    (* the heap after the 14 frame stores: they hit the thread stack, a client range (AI_frame) *)
    assert (HA1 : AHEAPa L RNG st LB m1).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI L RNG st LB m m1 [(SP0 + -160, SP0)] HA MU WM _).
      constructor; [|constructor]. cbn [fst snd]. left. left. split; lia. }
    assert (ULD : Z.land (SP0 + -160) 18446744073709551584 = SPF).
    { rewrite land_m32 by lia. clear - SP16 SF32 SFB. Z.div_mod_to_equations. lia. }
    rewrite ULD in *.
    replace (SP0 + -160 + 160) with SP0 in * by lia.
    eapply evtF_cut.
    { eapply (HSM1 L RNG st LB m1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRG fc 96 lo);
        rewrite ?unsigned_lit by lia; try reflexivity.
      - right; left; reflexivity.
      - exact HA1.
      - exact UAR.
      - split; [exact GOT| exact SHV].
      - exact MI.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK. lia.
      - lia.
      - unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK.
        assert (W1 : shz0 psegs m (SPF - 4096) 4096).
        { apply (shz0_sub psegs m (SP0 - W) W); [lia|lia|lia|lia|lia|exact SZ]. }
        unfold shz0, u8ro in *. eapply bytes_at_munch; [exact W1| exact MU|].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. split; [|exact I].
        unfold shadow_of, SHB, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
        change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
      - intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK in Hx.
        pose proof ST as (_ & _ & STa).
        destruct (STa (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
        unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
        rewrite ref_mrd_overlay in Hb by lia.
        rewrite Hb. discriminate.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize. cbn. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK. lia.
      - exact RSTK.
      - exact RIMG.
      - exact RFK. }
    intros ms' POST.
    destruct POST as (F0 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & EMS
                      & AGO & FKK & GR & SZ' & MI' & OUT).
    subst ms'.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs)
      with (seg_rom psegs).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite ?unsigned_lit in AGO, SZ' by lia.
    (* the image and the real frame lie outside stack_malloc_1's ranges *)
    assert (DJ : forall x, (0 <= x < AddrA.img_hi \/ SP0 + -160 <= x < SP0) ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out L ++
                   stk_out SPF OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK) x).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG st LB m1 HA1)
        as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
      intros x Hx.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_out stk_out app OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.in_franges].
      unfold shadow_of, SHB, nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.SM_STK,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in AF1.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      intros [H|[H|[H|[H|[]]]]]; Z.div_mod_to_equations; lia. }
    eapply rw_cells_agree in FR; [| exact AGO| intros x Hx; apply DJ; right; cbn in Hx; lia].
    eapply rw_cells_agree in GOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in SHV; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UAR; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    eapply rw_cells_agree in UGOT; [| exact AGO| intros x Hx; apply DJ; left; cbn in Hx; lia].
    assert (ST' : stk psegs m' lo (SP0 + -160)).
    { destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S2 a Ha) as (_ & b & Hb). rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
      assert (NN : m' (wa a) <> None) by (apply GR; rewrite Hb; discriminate).
      split.
      - unfold wview. destruct (m' (wa a)) eqn:E; [discriminate| contradiction].
      - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
        destruct (m' (wa a)) as [b'|] eqn:E; [eauto| contradiction]. }
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in MI', SZ', OUT.
    assert (GRm : forall x, m x <> None -> m' x <> None).
    { intros x Hx. destruct (A_armexitA.outside_decA [(SP0 + -160, SP0)] (bv_unsigned x)) as [O|(l & h & IN & R)].
      - apply GR. rewrite (MU x O); exact Hx.
      - cbn in IN. destruct IN as [E|[]]. injection E as <- <-.
        lazymatch goal with C : rw_cells psegs m' (SP0 + -160) _ |- _ =>
          eapply (A_armexitA.cells_someA m' (SP0 + -160)); [exact C| lia| cbn [cells_size csize Nat.add]; lia] end. }
    (* the frame's three pieces: the zero word, the 48-byte gap, the saves *)
    lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?rest) =>
      change (rw_cells psegs m' (SP0 + -160) ([c0] ++ [c1] ++ rest)) in FR end.
    apply rw_cells_app in FR. destruct FR as [FR0 FR12]. apply rw_cells_app in FR12. destruct FR12 as [FR1 FR2].
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FR1, FR2.
    assert (STF : stk psegs m' lo SPF).
    { destruct (stk_split psegs m' lo SPF (SP0 + -160) ST' ltac:(lia)) as [S1 _]. exact S1. }
    apply evtF_done. eapply K.
    - intros x Hx. destruct (ser_entW_out L lo SP0 SPF (bv_unsigned x) LO0 ltac:(lia) ltac:(lia) SPH Hx) as (NI & O).
      rewrite (AGO x NI). apply MU. exact O.
    - exact GRm.
    - intros a Ha HB. rewrite (FKK a Ha HB). apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [| exact I].
      destruct HB as [(b & Hb & R)|(a' & (cls & A' & n' & Hb & R) & ->)].
      + pose proof (LK b Hb) as AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB. lia.
      + pose proof (LK _ Hb) as AB. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr
                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in AB.
        unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    - exact MI'.
    - exact STF.
    - split; [exact GOT| exact SHV].
    - exact UAR.
    - exact UGOT.
    - eapply (ser_shz0_back L m m1 m' lo SP0 SPF W); try eassumption; try lia.
    - exact OUT.
    - exact FR0.
    - replace (SP0 + -152) with (SP0 + -160 + 8) by lia. exact FR1.
    - replace (SP0 + -104) with (SP0 + -160 + 8 + 48) by lia. exact FR2.
  Qed.
End SerEntA.

Definition A_SER_DISP : Z := (addr! (AddrA.f_dsl_serialize + 0x124)).    (** bltu a0 (= kind - 1), a1 (= 2) *)
Definition A_SER_BYTES : Z := (addr! (AddrA.f_dsl_serialize + 0x184)).   (** kinds 1 / 2: the inline byte loop (RAWZ) *)
Definition A_SER_K4 : Z := (addr! (AddrA.f_dsl_serialize + 0x138)).      (** kind 4 (K_INF): KI_HEAD *)
Definition A_SER_K3 : Z := (addr! (AddrA.f_dsl_serialize + 0x244)).      (** kind 3 (K_DEF): KD_HEAD *)
Definition A_SER_OTHER : Z := (addr! (AddrA.f_dsl_serialize + 0x2b4)).   (** any other kind: li a0,1 (OTHER) *)
(** the locals' 12 shadow bytes as the setup writes them: f1 x4, then f8 f2 f8 f2 f8 f2 f8 f3 (11-15: ser_shpat, 8 bytes) *)
Definition ser_shpatA : list cell :=
  map (fun x => C1 (Z_to_bv 8 x)) [-15; -15; -15; -15; -8; -14; -8; -14; -8; -14; -8; -13].

Section SerJoinA.
  Context {rc : runConstT}.

  (* a branch condition over literals, by computation *)
  Local Ltac ser_brc v :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with v by (vm_compute; reflexivity)
    end.

  (** + 0x7c -> + 0xac, the fake branch (a0 = F, a fake frame): s2 = s11 = F *)
  Lemma ser_join_fakeA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (F : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    0 < F < 2^64 ->
    Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 F) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 F) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 F) x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_SER_JOIN) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 F) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_SER_SMRET) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros FB K. unfold A_SER_SMRET, A_SER_JOIN in *.
    assert (NZ : bv_eqb (Z_to_bv 64 F) (Z_to_bv 64 0) = false).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.bv_eqb_neq. intro E.
      apply (f_equal bv_unsigned) in E. rewrite !wa_unsigned in E; lia. }
    (* mv s2,a0 ; j ; mv s11,s2 ; bnez s2 (taken) *)
    zstep. zstep. zstep. zstep. rewrite NZ. cbn [negb].
    apply evtF_done. exact K.
  Qed.

  (** + 0x7c -> + 0xac, the real-stack fallback (a0 = 0): s2 = 0, s11 = (SPF - 96) & -32 = SPF - 96 (SPF mod 32 = 0),
      one page       [SPF - 4096] := 0 (the loop runs once: s11 > SPF - 4096), sp = s11 *)
  Lemma ser_join_realA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (lo SPF : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    ATOP + 4096 <= lo -> lo + 4096 <= SPF - 96 -> SPF mod 32 = 0 -> SPF <= 2^47 ->
    stk psegs m lo SPF -> mem_inv psegs m -> rng RNG (SPF - 4096) 4096 ->
    (forall (m' : word -> option byte) (z10 : word),
       munch [(SPF - 4096, SPF - 4088)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk psegs m' lo SPF -> rw_cells psegs m' (SPF - 4096) [C8 (Z_to_bv 64 0)] ->
       Q (MS (mkR x1 (Z_to_bv 64 (SPF - 96)) x3 x4 x5 x6 x7 x8 x9 z10 x11 x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 0) x19 x20 x21 x22 x23 x24 x25 x26 (Z_to_bv 64 (SPF - 96)) x28 x29 x30 x31)
             FRG (Z_to_bv 64 A_SER_JOIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FRG (Z_to_bv 64 A_SER_SMRET) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros LOA LOS SF32 SPH ST MI RP K. unfold A_SER_SMRET, A_SER_JOIN in *.
    pose proof (@ATOP_lo rc) as ALO.
    destruct (stk_split psegs m lo (SPF - 4088) SPF ST ltac:(lia)) as [STa STb].
    destruct (stk_carve psegs m lo (SPF - 4088) 8 STa ltac:(cbn; lia)) as [STc [junk PR]].
    change (Z.of_nat 8) with 8 in STc, PR. replace (SPF - 4088 - 8) with (SPF + -4096) in STc, PR by lia.
    replace (SPF - 4096) with (SPF + -4096) in K by lia. replace (SPF - 4088) with (SPF + -4088) in K, STb by lia.
    clear STa ST.
    pose proof (munch_refl [(SPF + -4096, SPF + -4088)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv s2,a0 ; j ; mv s11,s2 ; bnez s2 (a0 = 0: not taken) *)
    zstep. zstep. zstep. zstep. ser_brc false.
    (* add a0,sp,-96 ; and s11,a0,-32 *)
    zstep. zstep.
    assert (L96 : Z.land (SPF + -96) 18446744073709551584 = SPF - 96).
    { rewrite land_m32 by lia. clear - SF32 LOS. Z.div_mod_to_equations. lia. }
    rewrite L96. clear L96.
    (* lui a0,0x1 ; sub sp,sp,a0 (the literal form of the address) ; sd zero,0(sp) ; blt s11,sp *)
    zstep. zstep. change (Z.add SPF (Z.opp 4096)) with (SPF + -4096).
    zstep. zstep.
    (* the       loop ends: s11 = SPF - 96 is not below sp = SPF - 4096 *)
    assert (BL : bv_lts (Z_to_bv 64 (SPF - 96)) (Z_to_bv 64 (SPF + -4096)) = false).
    { unfold bv_lts. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.bv_signed_small by (rewrite unsigned_lit by lia; lia).
      rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. }
    rewrite BL. clear BL.
    (* mv sp,s11 *)
    zstep.
    assert (S2 : stk psegs m0 (SPF + -4096) (SPF + -4088)).
    { pose proof (stk_of_rw_cells psegs m0 (SPF + -4096) _ PR) as S2.
      replace (SPF + -4096 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0)])) with (SPF + -4088) in S2 by (cbn; lia). exact S2. }
    assert (ST' : stk psegs m0 lo SPF).
    { eapply stk_merge; [eapply stk_merge; [exact STc| exact S2| lia]| exact STb| lia]. }
    apply evtF_done. eapply K; [exact MU| exact WM| exact MI| exact ST'| exact PR].
  Qed.

  (** the locals' 24 record bytes as three fresh 8-byte pieces (one per store) *)
  Lemma ser_cb24 : forall (m : word -> option byte) A (jr : list byte), rw_cells psegs m A [CB 24 jr] ->
    exists b0 b1 b2 : list byte, rw_cells psegs m A [CB 8 b0; CB 8 b1; CB 8 b2].
  Proof.
    intros m A jr H. apply (rw_cells_split_CB psegs m A [] 24 jr [] [8; 8; 8]%nat) in H; [| reflexivity].
    cbn [mk_CB_cells app] in H. do 3 eexists. exact H.
  Qed.

  (** + 0xac -> + 0x124 over the locals' frame L0 (F on the fake branch, SPF - 96 on the real one) and the sp the branch
      left (SPF or L0): [SPF + 48] := L0; L0's record (ASan's frame magic, AddrA.a_dsl_serialize_3, A_SER); s10 :=
      shadow_of L0 and its 12 bytes ser_shpatA; a0 := kind - 1, a1 := 2 *)
  Lemma ser_setupA : forall (Q : machine_state -> Prop) (RNG : footprint) (m : word -> option byte) (SP0 SPF L0 F k sp0 : Z)
      (jr jq : list byte)
      (y1 x3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x19 x20 x22 x24 x25 x26 y28 y29 y30 y31 : word)
      (FRG : bvmap 5 word) (fc : bv 32),
    0 < L0 -> L0 mod 32 = 0 -> (sp0 = SPF \/ sp0 = L0) -> SP0 <= 2^47 -> SPF mod 32 = 0 -> SP0 - 176 <= SPF <= SP0 - 160 ->
    ATOP + 4096 <= SPF ->
    ((ATOP + 4096 <= L0 /\ L0 + 96 <= SPF)
     \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk L0
          (L0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 1)) ->
    rw_cells psegs m L0 [CB 24 jr] -> rw_cells psegs m (SPF + 48) [CB 8 jq] ->
    rw_cells psegs m (shadow_of L0) [CB 12 (repeat (Z_to_bv 8 0) 12)] ->
    mem_inv psegs m -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG L0 24 -> rng RNG (shadow_of L0) 12 -> rng RNG (SPF + 48) 8 ->
    (forall (m' : word -> option byte) (z12 z13 z14 z15 z16 : word),
       munch [(SPF + 48, SPF + 56); (L0, L0 + 24); (shadow_of L0, shadow_of L0 + 12)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' L0 [C8 (Z_to_bv 64 1102416563); C8 (Z_to_bv 64 AddrA.a_dsl_serialize_3); C8 (Z_to_bv 64 A_SER)] ->
       rw_cells psegs m' (shadow_of L0) ser_shpatA ->
       rw_cells psegs m' (SPF + 48) [C8 (Z_to_bv 64 L0)] ->
       Q (MS (mkR y1 (Z_to_bv 64 sp0) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
                  (Z_to_bv 64 (k + -1)) (Z_to_bv 64 2) z12 z13 z14 z15 z16 y17
                  (Z_to_bv 64 F) x19 x20 (Z_to_bv 64 k) x22 (Z_to_bv 64 SHB) x24 x25 (Z_to_bv 64 (shadow_of L0)) (Z_to_bv 64 L0)
                  y28 y29 y30 y31)
             FRG (Z_to_bv 64 A_SER_DISP) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 sp0) x3 (Z_to_bv 64 RATP_A) y5 y6 y7 (Z_to_bv 64 SP0) (Z_to_bv 64 SPF)
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 F) x19 x20 (Z_to_bv 64 k) x22 (Z_to_bv 64 SHB) x24 x25 x26 (Z_to_bv 64 L0) y28 y29 y30 y31)
          FRG (Z_to_bv 64 A_SER_JOIN) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros L0P L32 SPE SPH SF32 SFB SPA L0B JR JQ SHC MI RIMG RL0 RSH RJQ K.
    unfold A_SER_JOIN, A_SER_DISP, A_SER in *.
    (* the three ranges apart, the shadow above the image *)
    assert (SBR : AddrA.img_hi <= Z.shiftr L0 3 + SHB /\ Z.shiftr L0 3 + SHB + 12 <= SPF /\
                  (Z.shiftr L0 3 + SHB + 12 <= L0 \/ L0 + 24 <= Z.shiftr L0 3 + SHB) /\ L0 + 24 <= SPF + 48).
    { pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in L0B.
      change (2 ^ (6 + 1)) with 128 in L0B.
      unfold SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - L0B L0P SPA SFB SPH AL AH. Z.div_mod_to_equations. lia. }
    destruct (ser_cb24 m L0 jr JR) as (b0 & b1 & b2 & JR3). clear JR.
    change (shadow_of L0) with (Z.shiftr L0 3 + SHB) in SHC, RSH.
    change (id (rw_cells psegs m (Z.shiftr L0 3 + SHB) [CB 12 (repeat (Z_to_bv 8 0) 12)])) in SHC.
    pose proof (munch_refl [(SPF + 48, SPF + 56); (L0, L0 + 24)] m) as MU2. pose proof (wmono_refl psegs m) as WM2.
    pose proof (munch_refl [(SPF + 48, SPF + 56); (L0, L0 + 24); (Z.shiftr L0 3 + SHB, Z.shiftr L0 3 + SHB + 12)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd s11,48(s1) *)
    zstep.
    (* lui ; auipc ; auipc ; srl s10,s11,3 ; li a3,-14 ; li a4,-8 ; li a5,-15 ; li a6,-13 ; addw ; add ; add *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the record: sd a0,0(s11) ; sd a1,8(s11) ; sd a2,16(s11) *)
    zstep. zstep. zstep.
    (* add a0,s5,-1 ; add s10,s10,s7 *)
    zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC2 : rw_cells psegs mc (Z.shiftr L0 3 + SHB) [CB 12 (repeat (Z_to_bv 8 0) 12)]) end.
    { unfold id in SHC. eapply rw_cells_munch; [exact SHC| exact MU2|]. intros x Hx. cbn in Hx. cbn [outside].
      split; [lia|]. split; [lia| exact I]. }
    clear SHC MU2 WM2. set (SBa := Z.shiftr L0 3 + SHB) in *.
    assert (ESB : id (SBa = Z.shiftr L0 3 + SHB)) by reflexivity.
    clearbody SBa.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SHC1 : rw_cells psegs mc SBa (repeat (C1 (Z_to_bv 8 0)) 12)) end.
    { destruct SHC2 as ((WF & BA) & WR). split; [split|]; [cbn; repeat split| exact BA| exact WR]. }
    clear SHC2. cbn [repeat] in SHC1.
    vnv_hide_cells_but SHC1.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (munch_refl [(SBa, SBa + 12)] mc) as MU3; pose proof (wmono_refl psegs mc) as WM3 end.
    (* the byte stores normalise a literal register only when it is nonnegative *)
    replace (Z_to_bv 64 (-8)) with (Z_to_bv 64 18446744073709551608) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-14)) with (Z_to_bv 64 18446744073709551602) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-13)) with (Z_to_bv 64 18446744073709551603) by (apply Z_to_bv_eqm; reflexivity).
    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 18446744073709551601) by (apply Z_to_bv_eqm; reflexivity).
    (* sb a5,0 .. 3 (f1) *)
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    (* li a1,2 *)
    zstep.
    (* sb a4,4 ; sb a3,5 ; sb a4,6 ; sb a3,7 ; sb a4,8 ; sb a3,9 ; sb a4,10 ; sb a6,11 *)
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    zstep; try rewrite le1_Z; try mem_after_store.
    vnv_unhide_cells MU3. clear MU3 WM3.
    assert (E15 : Z_to_bv 8 18446744073709551601 = Z_to_bv 8 (-15)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E13 : Z_to_bv 8 18446744073709551603 = Z_to_bv 8 (-13)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E14 : Z_to_bv 8 18446744073709551602 = Z_to_bv 8 (-14)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    assert (E8 : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; rewrite !Z_to_bv_unsigned; reflexivity).
    rewrite ?E15, ?E13, ?E14, ?E8 in SHC1.
    apply evtF_done.
    unfold id in ESB. subst SBa. change (Z.shiftr L0 3 + SHB) with (shadow_of L0) in SHC1, MU.
    eapply K; [exact MU| exact WM| exact MI| exact JR3| | exact JQ].
    unfold ser_shpatA. cbn [map]. exact SHC1.
  Qed.

  Local Ltac ser_brs v k :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      replace c with v by
        (unfold bv_ltu, bv_eqb; rewrite ?unsigned_lit by lia;
         destruct (Z.ltb_spec (k + -1) 2), (Z.eqb_spec k 3), (Z.eqb_spec k 4); cbn [negb];
         first [reflexivity | (exfalso; lia)])
    end.

  (** + 0x124: bltu a0 (= kind - 1), a1 (= 2) -> the bytes ; li a0,3 ; beq s5,a0 -> kind 3 ; li a0,4 ;
      bne s5,a0 -> any other kind | kind 4 *)
  Lemma ser_dispA : forall (Q : machine_state -> Prop) (RNG : footprint) (k : Z) (m : word -> option byte)
      (FRG : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= k < 2^63 ->
    (k = 1 \/ k = 2 ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (k + -1)) (Z_to_bv 64 2) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FRG (Z_to_bv 64 A_SER_BYTES) fc None m (seg_rom psegs))) ->
    (k = 3 ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 3) (Z_to_bv 64 2) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FRG (Z_to_bv 64 A_SER_K3) fc None m (seg_rom psegs))) ->
    (k = 4 ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) (Z_to_bv 64 2) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FRG (Z_to_bv 64 A_SER_K4) fc None m (seg_rom psegs))) ->
    (k < 1 \/ 4 < k ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 4) (Z_to_bv 64 2) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FRG (Z_to_bv 64 A_SER_OTHER) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (k + -1)) (Z_to_bv 64 2) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (Z_to_bv 64 k) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FRG (Z_to_bv 64 A_SER_DISP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros KR K12 K3 K4 KD.
    unfold A_SER_DISP, A_SER_BYTES, A_SER_K3, A_SER_K4, A_SER_OTHER in *.
    assert (KC : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ 5 <= k) by lia.
    destruct KC as [->|[->|[->|[->|[->|K5]]]]].
    - zstep. ser_brc false. zstep. zstep. ser_brc false. zstep. zstep. ser_brc true. apply KD. lia.
    - zstep. ser_brc true. apply K12. lia.
    - zstep. ser_brc true. apply K12. lia.
    - zstep. ser_brc false. zstep. zstep. ser_brc true. apply K3. reflexivity.
    - zstep. ser_brc false. zstep. zstep. ser_brc false. zstep. zstep. ser_brc false. apply K4. reflexivity.
    - zstep. ser_brs false k. zstep. zstep. ser_brs false k. zstep. zstep. ser_brs true k. apply KD. lia.
  Qed.
End SerJoinA.

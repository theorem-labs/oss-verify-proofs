(*                         (                   ;                     the wrapper is this claim's, one home for the seven tops):
   NEW AU text, not a port of 11-15 A_serWrapA. Tree path D17b/DUAU/Tr2/Sp/A_serWrapA.v.
   Statements        (                  ; ser_frontA_stmt's premise S_A F + 20 <= al_top          ); every lemma PROVED.
   dsl_serialize's frame around a kind body, chained from          's ENT and TAIL (A_serEntAW) and SerFrameA's two closes:
   - ser_frontA: f_dsl_serialize (ser_stmtA's entry, MemInvAc opened as A_minvA.MemInvAo) -> + 0x134 (A_SER_DISP), by
     ser_entryA (HSM1) and ser_setupA. SPF = sp - 128 (actx_okA: sp mod 32 = 0). Its facts at the memory m1 there, bundled
     as ser_entfA: F0's place, the K kit's kgeoA at SPF over LB1 = FKBo 1 F0 :: LB with the window WT = ser_kwinA, the call
     facts ser_memA at m1 (stack budget ARM_STACK_A - 128 below SPF), the step's frame m -> m1 (munch over vnv_entW at sp,
     fk_keep LB, growth), the stack shadow at sp.
   - ser_backA: + 0x540 (A_SER_REL) -> ret, by ser_relA (FREL; the slot flag cell from LAWS's al_fake_flag) and SerFrameA's
     minvc_close_serA / presFA_ser_closeA (the RelroLawsA laws from RelroCellsA, LR_FRAMEs = lib_lawsA's ll_frame_sA): from
     a body's kinvA (base memory m1) to ser_postrA, ser_postA with the return value r (ser_postA is r = 0).
   - ser_kbodyA: the kind-body premise, A_serInfA.ki_body_stmt's form at the K entry pc (+ 0x148 / + 0x2f4) with ser_entfA's
     facts, back at + 0x540 with a0 = 0 and kinvA .. m1 m' X.
   - ser_wrap_kA: ser_stmtA kind streamf for kind 4 (+ 0x148) or 3 (+ 0x2f4) from the body premise, per slot.
   - penvA_m_serA (the approved statement, in its own file Sp/PenvSerA.v so that its proof keeps PenvKeepA's import set):
     PenvKeepA.penvA_m_keepA with the keep stated over the image outside ser_win. penvA_m_keepA asks that every aci range is
     kept, and a step that writes ser_win cannot give that, since ser_win lies in the DSLC aci band. penvA_m reads only the
     stack guard, the stdio buffer range and the R segment.
   The proofs' address facts (outside_appLA, ser_setup_subA, ser_shF0_rngA, stk_wmono_hiW = ASpKitW.stk_wmono_hi as is,
   ser_heapsh_keepA, ser_f0_apartA, ser_lbxA, ser_kgeoA) are local. The back's keep runs the whole step as ONE chain
   (ENT's munch / fk_keep, the body's ser_keepA, TAIL's munch). presFA's fake-frame clause takes a heap-kind block of ac_fk
   by AI_block's ablock_shadow at both ends. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA ShadowWrA PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DState VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_vnvA A_serU32A A_serCallA A_serEntA A_minvA ArmFrameA SerFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serEntAW A_serKeptA NoteKitA ShadowKitA RelroCellsA PenvSerA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKhdA A_serKkitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.
#[local] Abbreviation C8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8.
#[local] Abbreviation CB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB.

(** the class-1 frame block at F0 *)
Definition fkb1A (F0 : Z) : ablock :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 1) F0
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1).

(** the K bodies' window: what they and their callees write (the K kit's own bytes, ser_win, the ENT window at SPF, S) *)
Definition ser_kwinA (L : alayout) (lo S SPF F0 : Z) : list (Z * Z) :=
  kownW SPF F0
  ++ [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win)]
  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo SPF ++ [(S, S + 20)].

Section SerWrapDefsA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  (** ENT's facts at + 0x134 (memory m1; entry memory m; sp at entry SP0, SPF = SP0 - 128) *)
  Definition ser_entfA (L : alayout) (RNG : footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB : list ablock) (S SP0 lo F0 : Z) (m m1 : mem) : Prop :=
    0 < F0 /\ F0 mod 64 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= F0
    /\ F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ
    /\ kgeoA L RNG LB (fkb1A F0 :: LB) (ser_kwinA L lo S (SP0 - 128) F0) S (SP0 - 128) F0 lo (ARM_STACK_A - 128)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serCallA.ser_memA AI L RNG st (fkb1A F0 :: LB) S (SP0 - 128) lo (ARM_STACK_A - 128) m1
    /\ munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo SP0) m m1
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB m m1
    /\ (forall x, m x <> None -> m1 x <> None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m1 SP0 ARM_STACK_A.

  (** the kind-body premise (A_serInfA.ki_body_stmt's conclusion form): entry pc KPC with a0 = s5 = kind, s3 = S, s4 = the
      payload pv, s6 = n; back at + 0x540 with a0 = 0, the K kit's kinvA from m1 for the stream X *)
  Definition ser_kbodyA (KPC kind : Z) (L : alayout) (RNG : footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB : list ablock) (S SP0 lo pv n : Z) (X : list Z) (m : mem) : Prop :=
    forall (Q : machine_state -> Prop) (m1 : mem) (F0 : Z) (w0 w1 w2 : word) (jk : list byte)
           (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x23 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      ser_entfA L RNG st LB S SP0 lo F0 m m1 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA m1 S [] ->
      rw_cells psegs m1 F0 [C8 w0; C8 w1; C8 w2; CB 96 jk;
                            C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 F0))] ->
      rw_cells psegs m1 (shadow_of F0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_shpat ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      (forall (m' : mem) (fc' : bv 32) (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z19 z20 z21 z22 z23 z24 z28 z29 z30 z31 : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
         kinvA AI L RNG st LB (fkb1A F0 :: LB) (ser_kwinA L lo S (SP0 - 128) F0) S (SP0 - 128) F0 lo (ARM_STACK_A - 128)
           (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 1 F0)) (-8) (-8) (-8) (-8) (-8) (-8) m1 m' X ->
         evtF psegs RNG Q
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
              (mkR z1 (wz (SP0 - 128)) x3 (wz RATP_A) z5 z6 z7 (wz SP0) (wz (SP0 - 128)) (wz 0) z11 z12 z13 z14 z15 z16 z17
                 (wz F0) z19 z20 z21 z22 z23 z24 (wz (shadow_of F0)) (wz F0) (wz SHB) z28 z29 z30 z31)
              FR (wz A_SKH_REL) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
      evtF psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (mkR x1 (wz (SP0 - 128)) x3 (wz RATP_A) x5 x6 x7 (wz SP0) (wz (SP0 - 128)) (wz kind) x11 x12 x13 x14 x15 x16 x17
              (wz F0) (wz S) (wz pv) (wz kind) (wz n) x23 x24 (wz (shadow_of F0)) (wz F0) (wz SHB) x28 x29 x30 x31)
           FR (wz KPC) fc None m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
End SerWrapDefsA.

(* ===================================================================== *)
(** ** the frame's address facts                                        *)
(* ===================================================================== *)
Lemma outside_appLA : forall (W1 W2 : list (Z * Z)) x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x H; cbn [app outside] in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [A B]. split; [split; [exact H1| exact A]| exact B].
Qed.

(** ser_setupA's three windows lie in ENT's window at the entry sp *)
Lemma ser_setup_subA : forall (L : alayout) lo SP0 F0,
  lo <= SP0 - 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= F0 ->
  F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ ->
  F0 mod 64 = 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L ->
  sub_fp [(SP0 - 128 + 16, SP0 - 128 + 24); (F0, F0 + 24); (shadow_of F0, shadow_of F0 + 16)]
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW L lo SP0).
Proof.
  intros L lo SP0 F0 H1 H2 H3 H4 H5 x Hx.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW in Hx. cbn [outside] in *.
  rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
  destruct Hx as (O1 & O2 & O3 & O4 & _).
  set (fk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) in *.
  repeat split; try exact I; Z.div_mod_to_equations; lia.
Qed.

(** F0's shadow inside the fake region's shadow (afake_rng's second piece) *)
Lemma ser_shF0_rngA : forall (RNG : footprint) (L : alayout) F0,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L <= F0 ->
  F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L -> F0 mod 8 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of F0) 16.
Proof.
  intros RNG L F0 R H1 H2 H3 H4. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R| |];
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *;
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB;
    rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    set (fk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) in *;
    Z.div_mod_to_equations; lia.
Qed.

(** ASpKitW.stk_wmono_hi, as is (DAUImg's overlay lemmas): the stack above the image stays readable and writable across
    a step that keeps writability *)
Lemma stk_wmono_hiW : forall (m m' : mem) lo hi, stk psegs m lo hi -> wmono psegs m m' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) WM HI. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). pose proof (WM _ WV) as WV'.
  split; [exact WV'|].
  rewrite ref_mrd_overlay by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; lia).
  rewrite ref_wview_overlay in WV' by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; lia).
  destruct (m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)) as [b'|]; [eexists; reflexivity| contradiction].
Qed.

Section SerWrapKitA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** a heap block's shadow is the heap's at every memory where the heap stands with the block (AI_block's
      ablock_shadow), so two such memories agree on it *)
  Lemma ser_heapsh_keepA : forall L RNG st LB (m m'' : mem) p A n x,
    AHEAPa L RNG st LB m -> AHEAPa L RNG st LB m'' ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= x < A + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' (shadow_of x).
  Proof.
    intros L RNG st LB m m'' p A n x H1 H2 Hb Hx.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n H1 Hb)
      as (_ & (ABK & N0 & AT & A16) & _ & _ & SB1 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n H2 Hb)
      as (_ & _ & _ & _ & SB2 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    set (g := x / 8 - A / 8).
    assert (G0 : 0 <= g) by (unfold g; clear - Hx; Z.div_mod_to_equations; lia).
    assert (G1 : 8 * g < n) by (unfold g; clear - Hx A16; Z.div_mod_to_equations; lia).
    assert (E : shadow_of x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + g).
    { unfold g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. rewrite Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. unfold SHB. lia. }
    specialize (SB1 g G0 G1). specialize (SB2 g G0 G1). rewrite <- E in SB1, SB2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA.
    rewrite SB1, SB2. split; [reflexivity|]. intros _. unfold wview. rewrite SB2. discriminate.
  Qed.

  (** the frame block F0 apart from every block of LB, and each of LB's blocks in a client window *)
  Lemma ser_f0_apartA : forall L RNG st LB F0 (m1 : mem) b,
    AHEAPa L RNG st (fkb1A F0 :: LB) m1 -> In b LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= F0
    \/ F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b.
  Proof.
    intros L RNG st LB F0 m1 b HA Hb.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA) as ND.
    apply NoDup_cons_iff in ND. destruct ND as [NIN _].
    assert (NE : b <> fkb1A F0) by (intros ->; exact (NIN Hb)).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ b (fkb1A F0) HA
                (or_intror Hb) (or_introl eq_refl) NE) as [D|D];
      unfold fkb1A in D; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D;
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) with 128 in D; lia.
  Qed.

  (** a byte of a block of LB, or the shadow of a byte of a fake frame of LB: below ATOP, apart from F0's frame and from
      F0's 16 shadow bytes *)
  Lemma ser_lbxA : forall L RNG st LB F0 (m1 : mem) x,
    AHEAPa L RNG st (fkb1A F0 :: LB) m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk LB ->
    F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB x
     \/ exists a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB a' /\ x = shadow_of a') ->
    x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP /\ ~ (F0 <= x < F0 + 128) /\ ~ (shadow_of F0 <= x < shadow_of F0 + 16).
  Proof.
    intros L RNG st LB F0 m1 x HA LKB F64 ABK X.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct X as [(b & Hb & H1 & H2)|(a' & (cls & FA & fn & Hb & H1 & H2) & ->)].
    - pose proof (LKB b Hb) as AB. pose proof (ser_f0_apartA L RNG st LB F0 m1 b HA Hb) as D.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, SHB in *.
      clear - H1 H2 AB D ABK AL AH F64. Z.div_mod_to_equations. lia.
    - pose proof (LKB _ Hb) as AB. pose proof (ser_f0_apartA L RNG st LB F0 m1 _ HA Hb) as D.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB, D.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, SHB in *.
      clear - H1 H2 AB D ABK AL AH F64. Z.div_mod_to_equations. lia.
  Qed.

  (** kgeoA at SPF = SP0 - 128 over LB1 = fkb1A F0 :: LB with the K window ser_kwinA *)
  Lemma ser_kgeoA : forall L RNG st LB S SP0 lo F0 (m1 : mem),
    AHEAPa L RNG st (fkb1A F0 :: LB) m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L LB 0 ->
    0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + ARM_STACK_A <= SP0 -> SP0 mod 32 = 0 -> S = SP0 + 504 ->
    S + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of lo)
      (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    kgeoA L RNG LB (fkb1A F0 :: LB) (ser_kwinA L lo S (SP0 - 128) F0) S (SP0 - 128) F0 lo (ARM_STACK_A - 128).
  Proof.
    intros L RNG st LB S SP0 lo F0 m1 HA LKB SM0 F0P F64 ABK FKB LO LOS SP32 HS STOP R1 R2 R3 RK.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & TOP4 & TOP47 & _ & _ & _ & FKLO & FKHI).
    assert (SPW : (SP0 - 128 - (ARM_STACK_A - 128)) mod 32 = 0) by (unfold ARM_STACK_A; clear - SP32; Z.div_mod_to_equations; lia).
    unfold ARM_STACK_A in *.
    assert (DJ : forall b, In b LB ->
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= F0
               \/ F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
      by (intros b Hb; exact (ser_f0_apartA L RNG st LB F0 m1 b HA Hb)).
    assert (S8 : S mod 8 = 0) by (clear - SP32 HS; subst S; Z.div_mod_to_equations; lia).
    assert (SPA : (SP0 - 128) mod 32 = 0) by (clear - SP32; Z.div_mod_to_equations; lia).
    assert (T8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L mod 8 = 0) by (clear - TOP4; Z.div_mod_to_equations; lia).
    unfold kgeoA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serCallA.ser_geoA.
    split.
    { split; [exact S8|]. split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO; lia|].
      split; [lia|]. split; [lia|]. split; [exact SPA|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact SPW|].
      split; [lia|].
      split.
      { intros b [<-|Hb]; [| exact (LKB b Hb)]. unfold fkb1A.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) with 128. exact ABK. }
      split; [exact FKB|]. split; [lia|].
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.sm_free_consA L LB 0 1 F0 _ ltac:(lia) SM0)|].
      split; [exact R1|]. split; [exact R3|]. split; [exact RK|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R1| lia| lia]|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R2| |];
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div;
        clear - LO LOS HS STOP S8 T8; Z.div_mod_to_equations; lia. }
    split; [lia|]. split; [left; reflexivity|]. split; [exact F0P|]. split; [exact F64|]. split; [lia|].
    split; [intros b Hb; right; exact Hb|].
    (* the kept bytes: outside WT, in a block of LB, or the shadow of a fake frame of LB *)
    assert (KB : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LB x ->
               x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP
               /\ (x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= x)
               /\ (x < F0 \/ F0 + 128 <= x)).
    { intros x (b & Hb & H1 & H2). pose proof (LKB b Hb) as AB. pose proof (DJ b Hb) as D.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in *. clear - H1 H2 AB D AL. lia. }
    assert (KF : forall a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB a' ->
               0 <= a' < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP /\ (a' < F0 \/ F0 + 128 <= a')).
    { intros a' (cls & FA & fn & Hb & H1 & H2). pose proof (LKB _ Hb) as AB. pose proof (DJ _ Hb) as D.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB, D.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB.
      clear - H1 H2 AB D AL. lia. }
    assert (F0B : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= F0 /\ F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS)
                  \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= F0 /\ F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP))
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; lia).
    assert (WTS : forall x, outside (ser_kwinA L lo S (SP0 - 128) F0) x ->
               outside (kownW (SP0 - 128) F0) x /\ ~ (lo <= x < SP0 - 128) /\ ~ (S <= x < S + 20)).
    { intros x O. unfold ser_kwinA in O. apply outside_appLA in O as [O1 O]. apply outside_appLA in O as [_ O].
      apply outside_appLA in O as [O2 O3].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW in O2. cbn [outside] in O2, O3.
      split; [exact O1|]. split; [exact (proj1 O2)| exact (proj1 O3)]. }
    split.
    { intros x Hx [O|[B|(a' & FK & ->)]].
      - exact (proj1 (WTS x O)).
      - pose proof (KB x B) as (B1 & B2 & B3). unfold kownW. cbn [outside].
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
        unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
        clear - B1 B2 B3 LO LOS AH F0B F64. repeat split; try exact I; Z.div_mod_to_equations; lia.
      - pose proof (KF a' FK) as (K1 & K2). unfold kownW. cbn [outside].
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
        unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *.
        clear - K1 K2 LO LOS AL AH F0B F64. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split.
    { intros x O. unfold ser_kwinA in O. apply outside_appLA in O as [_ O]. apply outside_appLA in O as [_ O]. exact O. }
    split.
    { intros x Hx [O|[B|(a' & FK & ->)]]; cbn [outside].
      - pose proof (WTS x O) as (_ & O2 & O3). repeat split; try exact I; [exact O3| lia].
      - pose proof (KB x B) as (B1 & _). repeat split; try exact I; lia.
      - pose proof (KF a' FK) as (K1 & _). rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
        unfold SHB. clear - K1 LO LOS AL AH HS. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    intros x Hx [O|[B|(a' & FK & ->)]]; cbn [outside].
    - pose proof (WTS x O) as (_ & O2 & _). repeat split; try exact I; lia.
    - pose proof (KB x B) as (B1 & _). repeat split; try exact I; lia.
    - pose proof (KF a' FK) as (K1 & _). rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      unfold SHB. clear - K1 LO LOS AL AH. repeat split; try exact I; Z.div_mod_to_equations; lia.
  Qed.
End SerWrapKitA.

Section SerWrapA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** the premises: the library's law record (SerFrameA's LR_FRAMEs is its ll_frame_sA), the ASan laws (SerFrameA's
      LAWS; the flag cell by its al_fake_flag), ENT's class-1 allocator, TAIL's release *)
  Hypothesis LLAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lib_lawsA librep hp.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis HSM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 1.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.

  (** ser_postA with the return value r (ser_postA F .. = ser_postrA F .. 0 by unfolding) *)
  Definition ser_postrA (F : actxA) (RNG : footprint) (m : mem) (stream : list Z) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (r : Z) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MemInvA librep hp AI glob_shzA F RNG d s m' /\ S_cellsNA m' F stream
      /\ presFA AI F (winVSA F) m m'
      /\ shz0 psegs m' (S_A F) 20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m' (S_A F) 20.

  (** FRONT: the entry -> + 0x134, any kind k *)
  Definition ser_frontA_stmt : Prop :=
    forall (k : Z) (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (m : mem) (LA LBL : list ablk3) (errv : word)
           (Q : machine_state -> Prop)
           (ra gp t0 t1 t2 s0 s1 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_okA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 1 -> fpA F RNG ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      S_cells0A m F -> ac_s1 F = ac_sp F -> S_A F + 20 <= ac_ab F ->
      S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> shz0 psegs m (S_A F) 20 ->
      (forall (m1 : mem) (F0 : Z) (w0 w1 w2 : word) (jk : list byte)
              (y1 y5 y6 y7 z12 z13 z14 z15 y16 y17 y28 y29 y30 y31 : word),
         ser_entfA AI (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) (S_A F) (ac_sp F) (ac_lo F) F0 m m1 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA m1 (S_A F) [] ->
         rw_cells psegs m1 F0 [C8 w0; C8 w1; C8 w2; CB 96 jk;
                               C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 F0))] ->
         rw_cells psegs m1 (shadow_of F0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_shpat ->
         rw_cells psegs m1 (ac_sp F + -104) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
         evtF psegs RNG Q
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
              (mkR y1 (wz (ac_sp F - 128)) gp (wz RATP_A) y5 y6 y7 (wz (ac_sp F)) (wz (ac_sp F - 128)) (wz 2) (wz (k + -1))
                 z12 z13 z14 z15 y16 y17 (wz F0) (wz (S_A F)) a1 (wz k) a2 s7 s8 (wz (shadow_of F0)) (wz F0) (wz SHB) y28 y29 y30 y31)
              FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_DISP) fc None m1
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))) ->
      evtF psegs RNG Q
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (mkR ra (wz (ac_sp F)) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz k) a1 a2 (wz (S_A F)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize) fc None m
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).

  (** BACK: + 0x540 -> ret, from a body's kinvA (base m1, any local tags b4 .. b14), a0 = r *)
  Definition ser_backA_stmt : Prop :=
    forall (r : Z) (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (m : mem) (LA LBL : list ablk3) (errv : word)
           (m1 m' : mem) (F0 : Z) (X : list Z) (b4 b6 b8 b10 b12 b14 : Z)
           (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z19 z20 z21 z22 z23 z24 z28 z29 z30 z31 : word)
           (FR : bvmap 5 word) (fc' : bv 32),
      actx_okA F -> fpA F RNG ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      ac_s1 F = ac_sp F -> S_A F + 20 <= ac_ab F ->
      shz0 psegs m (S_A F) 20 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (S_A F) 20 ->
      ser_entfA AI (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) (S_A F) (ac_sp F) (ac_lo F) F0 m m1 ->
      rw_cells psegs m1 (ac_sp F + -104) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_saves ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
      kinvA AI (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)
        (fkb1A F0 :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)
        (ser_kwinA (ac_L F) (ac_lo F) (S_A F) (ac_sp F - 128) F0) (S_A F) (ac_sp F - 128) F0 (ac_lo F) (ARM_STACK_A - 128)
        (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 F0)) b4 b6 b8 b10 b12 b14 m1 m' X ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
      evtF psegs RNG (ser_postrA F RNG m X d s ra (wz (ac_sp F)) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
           (mkR z1 (wz (ac_sp F - 128)) gp (wz RATP_A) z5 z6 z7 (wz (ac_sp F)) (wz (ac_sp F - 128)) (wz r) z11 z12 z13 z14 z15 z16 z17
              (wz F0) z19 z20 z21 z22 z23 z24 (wz (shadow_of F0)) (wz F0) (wz SHB) z28 z29 z30 z31)
           FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.A_SER_REL) fc' None m'
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).

  (** THE WRAPPER for K_INF (kind 4, + 0x148) and K_DEF (kind 3, + 0x2f4): ser_stmtA from the kind body, per slot *)
  Definition ser_wrap_kA_stmt : Prop :=
    forall (kind KPC : Z) (streamf : DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> option (list Z)),
      (kind = 4 /\ KPC = A_SKH_K4) \/ (kind = 3 /\ KPC = A_SKH_K3) ->
      (forall (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
              (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (i : N) (o : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)
              (n : Z) (stream : list Z) (m : mem) (LA LBL : list ablk3) (errv : word),
         actx_okA F -> fpA F RNG ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> S_cells0A m F ->
         ac_s1 F = ac_sp F -> S_A F + 20 <= ac_ab F ->
         (i < 16)%N ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty
           = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := kind; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some o;
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := n |} ->
         streamf d o n = Some stream ->
         ser_kbodyA AI KPC kind (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) (S_A F) (ac_sp F) (ac_lo F)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (pws c) 0) n stream m) ->
      ser_stmtA librep hp AI glob_shzA kind streamf.

  (* ===================================================================== *)
  (** ** FRONT: ser_entryA, then ser_setupA                                *)
  (* ===================================================================== *)
  Lemma ser_frontA : ser_frontA_stmt.
  Proof.
    intros k F RNG d s c m LA LBL errv Q ra gp t0 t1 t2 s0 s1 a1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           AOK SM1 FP MO SC0 S1E SAB STOP SZS K.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) in HP.
    pose proof AOK as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    pose proof RT as (SHB0 & UAR0 & UGOT & _ & _).
    pose proof FP as (FR1 & FR2 & FR3 & FR4 & FRK & _).
    pose proof FRK as (RK1 & RK2 & RK3).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HS : S_A F = ac_sp F + 504) by (unfold S_A, A_S_OFF; rewrite S1E; reflexivity).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk_LBa AI _ _ _ F LA LBL m HP A10) as LKB.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA LBL 1 SM1) as SMB1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA LBL 0 A18) as SMB0.
    pose proof A3 as A3'. unfold ARM_STACK_A in A3'.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut; [| intros ms' HQ; exact HQ].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntAW.ser_entryA AI HSM1 (evtF psegs RNG Q) m (ac_L F) RNG
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)
              (ac_sp F) (ac_sp F - 128) (ac_lo F) ARM_STACK_A).
    - lia.
    - lia.
    - unfold ARM_STACK_A; lia.
    - unfold ARM_STACK_A; lia.
    - unfold ARM_STACK_A; clear - A1; Z.div_mod_to_equations; lia.
    - lia.
    - clear - A1; Z.div_mod_to_equations; lia.
    - clear - A1; Z.div_mod_to_equations; lia.
    - lia.
    - exact STK.
    - exact MI.
    - exact SHB0.
    - exact UAR0.
    - exact UGOT.
    - exact HP.
    - exact LKB.
    - exact A9.
    - exact A8.
    - exact SZS0.
    - exact SMB1.
    - exact FR1.
    - exact FR3.
    - exact FRK.
    - intros m' F0 jq j0 j1 j2 jk y1 y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 y28 y29 y30 y31
             MU0 GR0 FK0 MI0 ST0 SHB1 UAR1 UGOT1 SZ0 F0P F64 ABK FLO FHI HA0 SZF SWF CF CSL CSV.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA0)
        as (_ & TOP4 & TOP47 & _ & _ & _ & FKLO & FKHI).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKLO.
      assert (F0AT : F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FHI; lia).
      assert (F0LO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= F0)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK; lia).
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut; [| intros ms' HQ; exact HQ].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntAW.ser_setupA (evtF psegs RNG Q) RNG m' (ac_sp F) (ac_sp F - 128) F0 k j0 j1 j2
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 F0)) jk jq).
      + exact F0P.
      + exact F64.
      + exact ABK.
      + lia.
      + lia.
      + lia.
      + clear - A1; Z.div_mod_to_equations; lia.
      + lia.
      + exact SZF.
      + exact SWF.
      + exact CF.
      + exact CSL.
      + exact MI0.
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RK1| lia|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *; lia.
      + eapply ser_shF0_rngA; [exact RK2| exact FLO| exact FHI| lia| clear - F64; Z.div_mod_to_equations; lia].
      + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FR1| lia| lia].
      + intros m1 z12 z13 z14 z15 MU1 WM1 MI1 CF1 CSH1 CSL1.
        (* the front's whole step m -> m1 is inside ENT's window at the entry sp *)
        assert (SUB : sub_fp [(ac_sp F - 128 + 16, ac_sp F - 128 + 24); (F0, F0 + 24); (shadow_of F0, shadow_of F0 + 16)]
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)))
          by (apply ser_setup_subA; [lia| exact FLO| exact FHI| exact F64| lia]).
        pose proof (munch_trans _ _ _ _ MU0 (munch_weaken _ _ _ _ SUB MU1)) as MU.
        (* what setup's three windows miss *)
        assert (OW : forall x, (0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi
                                \/ (ac_lo F <= x < ac_sp F - 128 + 16) \/ ac_sp F - 128 + 24 <= x
                                \/ (x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP /\ ~ (F0 <= x < F0 + 128)
                                    /\ ~ (shadow_of F0 <= x < shadow_of F0 + 16))) ->
                   outside [(ac_sp F - 128 + 16, ac_sp F - 128 + 24); (F0, F0 + 24); (shadow_of F0, shadow_of F0 + 16)] x).
        { intros x X. cbn [outside]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *.
          unfold SHB in *. clear - X F0LO F0AT A2 A3' AL AH F64. repeat split; try exact I; Z.div_mod_to_equations; lia. }
        (* growth m -> m1 *)
        assert (GR : forall x, m x <> None -> m1 x <> None).
        { intros x Hx. apply GR0 in Hx.
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.outside_decA
                      [(ac_sp F - 128 + 16, ac_sp F - 128 + 24); (F0, F0 + 24); (shadow_of F0, shadow_of F0 + 16)] (bv_unsigned x))
            as [O|(l & h & IN & R)].
          - rewrite (MU1 x O). exact Hx.
          - cbn [In] in IN. destruct IN as [E|[E|[E|[]]]]; injection E as <- <-.
            + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m1 (ac_sp F - 128 + 16));
                [exact CSL1| lia| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]; lia].
            + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m1 F0);
                [exact CF1| lia| cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]; lia].
            + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.cells_someA m1 (shadow_of F0));
                [exact CSH1| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB; clear - F0LO; Z.div_mod_to_equations; lia|
                 unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_shpat;
                 cbn [map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add]; lia]. }
        (* fk_keep LB m m1 *)
        assert (FK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m m1).
        { intros a Ha HB. rewrite <- (FK0 a Ha HB).
          change (Z_to_bv 64 a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a). apply MU1.
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. apply OW. right. right. right.
          exact (ser_lbxA AI _ _ _ _ F0 m' a HA0 LKB F64 ABK HB). }
        (* the heap at m1, with F0's block *)
        assert (HA1 : AHEAPa (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s)
                        (fkb1A F0 :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m1).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m' m1 _ HA0 MU1 WM1).
          apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd].
          - left. left. split; lia.
          - right. left. exists (fkb1A F0). split; [left; reflexivity|]. unfold fkb1A.
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) with 128. lia.
          - right. right. right. right. exists 1, F0, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1).
            split; [left; reflexivity|].
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) with 128.
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
            unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. clear - F64 F0P. Z.div_mod_to_equations. lia. }
        (* the stack's zero shadow at the entry sp, kept to m1 *)
        assert (SZ1 : shz0 psegs m1 (ac_sp F - ARM_STACK_A) ARM_STACK_A).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in SZ0.
          eapply (A_serKkitA.kk_shz0_keepA _ m' m1 _ _ SZ0 MU1). intros j Hj.
          pose proof (A_serKkitA.kk_nshz_al (ac_sp F - ARM_STACK_A) ARM_STACK_A) as NZ.
          unfold ARM_STACK_A in *.
          specialize (NZ ltac:(clear - A1; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(lia) ltac:(lia)).
          apply OW. right. right. right.
          pose proof ABK as ABK'.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK'.
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
          clear - Hj NZ A1 A2 A3' A4 A5 AL AH F0AT ABK' F64. Z.div_mod_to_equations. lia. }
        (* S's cells and S's shadow at m1 (ENT's window holds neither) *)
        pose proof A9 as A9'.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in A9'.
        assert (OV : forall x, ac_sp F <= x < 2^47 ->
                   outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) x).
        { intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Hx A2 A3' AL AH FKLO FKHI. repeat split; try exact I; Z.div_mod_to_equations; lia. }
        assert (OVS : forall i, 0 <= i < 3 ->
                   outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F))
                     (shadow_of (S_A F) + i)).
        { intros i Hi. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. rewrite HS.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Hi A1 A2 A3' A4 A5 AL AH FKLO FKHI A9'. repeat split; try exact I; Z.div_mod_to_equations; lia. }
        assert (SC1 : S_cells0A m1 F).
        { unfold S_cells0A in SC0 |- *. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m m1 _ _ SC0 MU).
          intros x Hx. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
          apply OV. lia. }
        assert (N3 : nshz (S_A F) 20 = 3%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          replace ((S_A F + 20 - 1) / 8 - S_A F / 8 + 1) with 3; [reflexivity|].
          rewrite HS. clear - A1. Z.div_mod_to_equations. lia. }
        assert (SB1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m1 (shadow_of (S_A F)) (repeat (Z_to_bv 8 0) 3)).
        { unfold shz0, u8ro in SZS. rewrite N3 in SZS.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch psegs _ m m1 _ _ SZS MU).
          intros i Hi. rewrite repeat_length in Hi. apply OVS. lia. }
        (* the call facts at m1, at SPF *)
        assert (SM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serCallA.ser_memA AI (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s)
                       (fkb1A F0 :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) (S_A F) (ac_sp F - 128) (ac_lo F)
                       (ARM_STACK_A - 128) m1).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serCallA.ser_memA.
          split; [eapply (stk_transport psegs _ m' m1 _ _ ST0 MU1 WM1); intros x Hx; left; apply OW; right; left; lia|].
          split; [exact MI1|].
          split.
          { destruct SHB1 as [G1 G2]. split.
            - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m' m1 _ _ G1 MU1). intros x Hx. apply OW. left.
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT in Hx. lia.
            - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m' m1 _ _ G2 MU1). intros x Hx. apply OW. left.
              cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in Hx. lia. }
          split.
          { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on in UAR1 |- *.
            eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m' m1 _ _ UAR1 MU1). intros x Hx. apply OW. left.
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR in Hx. lia. }
          split.
          { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m' m1 _ _ UGOT1 MU1). intros x Hx. apply OW. left.
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT in Hx. lia. }
          split; [exact HA1|].
          split; [| exact SB1].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
            [unfold ARM_STACK_A in *; lia| unfold ARM_STACK_A in *; lia| unfold ARM_STACK_A in *; lia| unfold ARM_STACK_A in *; lia
            | unfold ARM_STACK_A in *; lia| exact SZ1]. }
        eapply K.
        * unfold ser_entfA.
          refine (conj F0P (conj F64 (conj ABK (conj FLO (conj FHI (conj _ (conj SM (conj MU (conj FK (conj GR SZ1)))))))))).
          exact (ser_kgeoA AI (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s)
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)
                   (S_A F) (ac_sp F) (ac_lo F) F0 m1 HA1 LKB SMB0 F0P F64 ABK A9 A2 A3 A1 HS STOP FR1 FR2 FR3 FRK).
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA. rewrite firstn_nil.
          unfold S_cells0A in SC1. exact SC1.
        * exact CF1.
        * exact CSH1.
        * eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m' m1 _ _ CSV MU1). intros x Hx.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_saves in Hx.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
          apply OW. right. right. left. lia.
  Qed.

  (* ===================================================================== *)
  (** ** BACK: ser_relA, then SerFrameA's two closes                        *)
  (* ===================================================================== *)
  Lemma ser_backA : ser_backA_stmt.
  Proof.
    intros r F RNG d s c m LA LBL errv m1 m' F0 X b4 b6 b8 b10 b12 b14 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z19 z20 z21 z22 z23 z24 z28 z29 z30 z31 FR fc'
           AOK FP MO S1E SAB SZS SWS EF SAV KI FRM.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) in HP.
    pose proof AOK as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    pose proof FP as (FR1 & FR2 & FR3 & FR4 & FRK & _). pose proof FRK as (RK1 & RK2 & RK3).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (HS : S_A F = ac_sp F + 504) by (unfold S_A, A_S_OFF; rewrite S1E; reflexivity).
    pose proof A3 as A3'. unfold ARM_STACK_A in A3'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk_LBa AI _ _ _ F LA LBL m HP A10) as LKB.
    destruct EF as (F0P & F64 & ABK & FLO & FHI & KG & SM1 & MU & FK & GR & SZ1).
    destruct KI as (SM' & KP & WMk & SCX & KF).
    pose proof SM' as (ST' & MI' & SHB' & UAR' & UGOT' & HA' & SZ' & SB').
    destruct KF as ((hd & HD) & _ & _ & _ & _ & _ & _ & FLC & SHC).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA')
      as (_ & TOP4 & TOP47 & _ & _ & _ & FKLO & FKHI).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKLO.
    assert (F0AT : F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FHI; lia).
    pose proof ABK as ABK'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK'.
    pose proof A9 as A9'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in A9'.
    (* the slot flag of F0 (LAWS's al_fake_flag) *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_fake_flag AI glob_shzA LAWS) as FFLAG.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.fake_flag_lawA_r2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a in FFLAG.
    destruct (FFLAG (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s)
                (fkb1A F0 :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m' 1 F0
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) HA' (or_introl eq_refl))
      as (FLV & FLR & FLB & FLT & FLA & _).
    clear FFLAG.
    pose proof (FLA (fkb1A F0) (or_introl eq_refl)) as FLF0.
    unfold fkb1A in FLF0.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FLF0.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) with 128 in FLF0.
    pose proof FLB as FLB'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FLB'.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntAW.ser_relA AI FREL _ RNG (ac_L F)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) m'
              (ac_sp F) F0).
    - lia.
    - exact F64.
    - lia.
    - rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
      clear - ABK' AL AH F64. Z.div_mod_to_equations. lia.
    - rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB. clear - F0P. Z.div_mod_to_equations. lia.
    - rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
      clear - F0AT AL AH A2 A3'. Z.div_mod_to_equations. lia.
    - lia.
    - lia.
    - exact FLF0.
    - rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
      clear - FLB' ABK' AL AH F64. Z.div_mod_to_equations. lia.
    - lia.
    - exact HA'.
    - exact HD.
    - exact FLC.
    - exact FLV.
    - unfold A_serKhdA.kshpA in SHC. cbn [map] in SHC. exact SHC.
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.ser_keep_cellsA _ _ m1 m' _ _ SAV KP). intros x Hx. left.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_saves in Hx.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
      unfold ser_kwinA, kownW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [app outside].
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
      clear - Hx HS A2 A3' AL AH F0AT FKHI. repeat split; try exact I; Z.div_mod_to_equations; lia.
    - exact MI'.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RK1| lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *; lia.
    - eapply ser_shF0_rngA; [exact RK2| exact FLO| exact FHI| lia| clear - F64; Z.div_mod_to_equations; lia].
    - exact FLR.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FR1| lia| lia].
    - intros m'' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 MUR GRR MIR HAR.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs m m1 GR) as WM0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs m' m'' GRR) as WMR.
      pose proof (wmono_trans psegs _ _ _ (wmono_trans psegs _ _ _ WM0 WMk) WMR) as WM.
      (* the one keep of the whole run: ENT's (window or blocks), the body's (kept bytes), TAIL's (outside its 3 windows) *)
      assert (KX : forall x, 0 <= x < 2^64 ->
                 (outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)) x
                  \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) x
                  \/ exists a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) a'
                                /\ x = shadow_of a') ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.ser_keptA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)
                   (ser_kwinA (ac_L F) (ac_lo F) (S_A F) (ac_sp F - 128) F0) x ->
                 outside [(F0, F0 + 8); (shadow_of F0, shadow_of F0 + 16);
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 F0,
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 F0 + 1)] x ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' x).
      { intros x Hx K1 K2 K3. split; [| apply WM].
        rewrite (MUR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)) by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia; exact K3).
        rewrite (KP x Hx K2).
        destruct K1 as [O|K1].
        - apply MU. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. exact O.
        - exact (FK x Hx K1). }
      (* by kind of address *)
      assert (KIMG : forall x, 0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi ->
                 ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerFrameA.ser_winA x ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' x).
      { intros x Hx NW. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerFrameA.ser_winA in NW.
        apply KX; [lia| left| left|].
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Hx A2 A3' AL FKLO. repeat split; try exact I; Z.div_mod_to_equations; lia.
        - unfold ser_kwinA, kownW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [app outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Hx NW A2 A3' AL ABK' FKLO HS. repeat split; try exact I; Z.div_mod_to_equations; lia.
        - cbn [outside]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
          clear - Hx ABK' FLB'. repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (KSTK : forall x, ac_sp F <= x < 2^47 -> ~ (S_A F <= x < S_A F + 20) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' x).
      { intros x Hx NS. rewrite HS in NS.
        apply KX; [lia| left| left|].
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Hx A2 A3' AL AH FKHI. repeat split; try exact I; Z.div_mod_to_equations; lia.
        - unfold ser_kwinA, kownW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [app outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. rewrite HS.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Hx NS A2 A3' AL AH F0AT FKHI. repeat split; try exact I; Z.div_mod_to_equations; lia.
        - cbn [outside]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
          clear - Hx F0AT FLT A2 A3' AL AH. repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (KBLK : forall x, 0 <= x < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) x ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' x).
      { intros x Hx B. apply KX; [exact Hx| right; left; exact B| right; left; exact B|].
        pose proof (ser_lbxA AI _ _ _ _ F0 m' x HA' LKB F64 ABK (or_introl B)) as (X1 & X2 & X3).
        destruct B as (b & Hb & B1 & B2). pose proof (FLA b (or_intror Hb)) as FB.
        cbn [outside]. clear - X1 X2 X3 FB B1 B2. repeat split; try exact I; lia. }
      assert (KFSH : forall a', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) a' ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' (shadow_of a')).
      { intros a' FKa. pose proof FKa as (cls & FA & fn & Hb & H1 & H2). pose proof (LKB _ Hb) as AB.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AB.
        pose proof (ser_lbxA AI _ _ _ _ F0 m' (shadow_of a') HA' LKB F64 ABK (or_intror (ex_intro _ a' (conj FKa eq_refl)))) as (X1 & X2 & X3).
        apply KX.
        - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB. clear - H1 H2 AB AH. Z.div_mod_to_equations. lia.
        - right. right. exists a'. split; [exact FKa| reflexivity].
        - right. right. exists a'. split; [exact FKa| reflexivity].
        - cbn [outside]. split; [lia|]. split; [exact X3|]. split; [| exact I].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. unfold SHB in *.
          clear - FLB' H1 H2 AB AL AH. Z.div_mod_to_equations. lia. }
      assert (KISH : forall a', 0 <= a' < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' (shadow_of a')).
      { intros a' Ha. apply KX; [| left| left|].
        - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB. clear - Ha. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Ha A2 A3' AL AH FKLO FKHI A9'. repeat split; try exact I; Z.div_mod_to_equations; lia.
        - unfold ser_kwinA, kownW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [app outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Ha A2 A3' AL AH ABK' FKLO FKHI A9' HS. repeat split; try exact I; Z.div_mod_to_equations; lia.
        - cbn [outside]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
          clear - Ha ABK' FLB' AL AH. repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (KSSH : forall a', ac_sp F <= a' < 2^47 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' (shadow_of a')).
      { intros a' Ha. apply KX; [| left| left|].
        - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB. clear - Ha A2 A3' AL. Z.div_mod_to_equations. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Ha A2 A3' AL AH FKLO FKHI A9'. repeat split; try exact I; Z.div_mod_to_equations; lia.
        - unfold ser_kwinA, kownW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [app outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. rewrite HS.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Ha A2 A3' AL AH ABK' F0AT FKLO FKHI A9'. repeat split; try exact I; Z.div_mod_to_equations; lia.
        - cbn [outside]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
          clear - Ha ABK' FLB' F0AT A2 A3' AL AH. repeat split; try exact I; Z.div_mod_to_equations; lia. }
      (* ArmFrameA.keepA's addresses outside S and ser_win *)
      assert (KEEP : forall x, 0 <= x < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.keepA F LA LBL x ->
                 ~ (S_A F <= x < S_A F + 20) -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerFrameA.ser_winA x ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' x).
      { intros x Hx KA NS NW.
        destruct KA as [K1|[K2|[K3|[K4|(a' & [I1|I2] & ->)]]]].
        - apply KIMG; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in K1; lia| exact NW].
        - apply KSTK; [exact K2| exact NS].
        - apply KBLK; [exact Hx|]. destruct K3 as ([[p A] n] & Hb & B1 & B2).
          exists (to_ablock (p, A, n)). split.
          + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa. apply in_or_app. left. apply in_map. exact Hb.
          + unfold to_ablock, ab3_addr, ab3_size in *. cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in *. lia.
        - apply KBLK; [exact Hx|]. destruct A11 as (cf & Hcf & HVc).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.fk_fsize_2048 cf ltac:(unfold A_V_OFF, A_V_SIZE in HVc; lia)) as F2.
          exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf)
                    (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)). split.
          + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa. apply in_or_app. right. exact Hcf.
          + cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. lia.
        - apply KISH. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in I1. exact I1.
        - apply KFSH. destruct A11 as (cf & Hcf & HVc).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.fk_fsize_2048 cf ltac:(unfold A_V_OFF, A_V_SIZE in HVc; lia)) as F2.
          exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf). split; [| lia].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa. apply in_or_app. right. exact Hcf. }
      (* the stack's zero shadow at the entry sp, at m'' *)
      assert (SZR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m'' (ac_sp F) ARM_STACK_A).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m1 (ac_sp F - ARM_STACK_A) ARM_STACK_A
                      (ac_sp F - 128) 128) as T1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in SZ1, SZ' |- *.
        specialize (T1 ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A in *; lia) ltac:(lia)
                       ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A in *; lia) SZ1).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.ser_keep_munchA _ _ _ _ KP) as MUK.
        assert (T2 : shz0 psegs m' (ac_sp F - 128) 128).
        { eapply (A_serKkitA.kk_shz0_keepA _ m1 m' _ _ T1 MUK). intros j Hj.
          pose proof (A_serKkitA.kk_nshz_al (ac_sp F - 128) 128 ltac:(clear - A1; Z.div_mod_to_equations; lia) ltac:(reflexivity)
                        ltac:(lia) ltac:(lia)) as NZ.
          unfold ser_kwinA, kownW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_vnvA.vnv_entW. cbn [app outside].
          rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
          unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
          clear - Hj NZ A1 A2 A3' A4 A5 AL AH F0AT ABK' FKLO FKHI A9' HS. repeat split; try exact I; Z.div_mod_to_equations; lia. }
        assert (SZ'' : shz0 psegs m' (ac_sp F - ARM_STACK_A) (ARM_STACK_A - 128))
          by (replace (ac_sp F - ARM_STACK_A) with (ac_sp F - 128 - (ARM_STACK_A - 128)) by lia; exact SZ').
        assert (T3 : shz0 psegs m' (ac_sp F - ARM_STACK_A) (ARM_STACK_A - 128 + 128)).
        { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app psegs m' (ac_sp F - ARM_STACK_A) (ARM_STACK_A - 128) 128);
            [unfold ARM_STACK_A in *; lia| unfold ARM_STACK_A; lia| lia
            | unfold ARM_STACK_A; clear - A1; Z.div_mod_to_equations; lia| unfold ARM_STACK_A; clear - A1; Z.div_mod_to_equations; lia
            | unfold ARM_STACK_A in *; lia| exact SZ''|].
          replace (ac_sp F - ARM_STACK_A + (ARM_STACK_A - 128)) with (ac_sp F - 128) by lia. exact T2. }
        replace (ARM_STACK_A - 128 + 128) with ARM_STACK_A in T3 by lia.
        eapply (A_serKkitA.kk_shz0_keepA _ m' m'' _ _ T3 MUR). intros j Hj.
        pose proof (A_serKkitA.kk_nshz_al (ac_sp F - ARM_STACK_A) ARM_STACK_A
                      ltac:(unfold ARM_STACK_A; clear - A1; Z.div_mod_to_equations; lia) ltac:(reflexivity)
                      ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia)) as NZ.
        unfold ARM_STACK_A in *.
        cbn [outside]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB in *.
        clear - Hj NZ A1 A2 A3' A4 A5 AL AH F0AT ABK' FLB'. repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (N3 : nshz (S_A F) 20 = 3%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        replace ((S_A F + 20 - 1) / 8 - S_A F / 8 + 1) with 3; [reflexivity|].
        rewrite HS. clear - A1. Z.div_mod_to_equations. lia. }
      unfold ser_postrA.
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc', m''.
      split; [reflexivity|]. split; [exact FRM|].
      split.
      { exists c. apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m'' c)).
        exists LA, LBL, errv.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerFrameA.minvc_close_serA librep hp AI glob_shzA)
          with (m := m) (S0 := S_A F).
        all: try first [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_frame_sA librep hp LLAWS) | exact LAWS
                        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
                        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok].
        - exact (actx_okA_site F AOK).
        - lia.
        - exact SAB.
        - exact MO.
        - exact KEEP.
        - exact MIR.
        - exact (stk_wmono_hiW m m'' _ _ STK WM ltac:(lia)).
        - exact SZR.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in SW0 |- *.
          exact (wr_at_transport psegs _ _ _ _ SW0 WM).
        - exact HAR.
        - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.PenvSerA.penvA_m_serA AI m m'' _ _ _ _ _ _ _ _
                   (fun a Ha NW => KIMG a ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Ha; lia) NW)
                   (fun a' Ha' _ => KISH a' ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Ha'; lia))
                   HP HAR (proj1 PEN)). }
      split.
      { unfold S_cellsNA. cbv zeta. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA in SCX.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m' m'' _ _ SCX MUR). intros x Hx.
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
        cbn [outside]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div. unfold SHB.
        rewrite HS in Hx. clear - Hx A2 A3' AL AH F0AT FLT ABK'. repeat split; try exact I; Z.div_mod_to_equations; lia. }
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerFrameA.presFA_ser_closeA AI)
          with (m := m) (m1 := m'').
        all: try first [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_frame_sA librep hp LLAWS) | exact LAWS
                        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
                        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok].
        - exact (actx_okA_site F AOK).
        - exact S1E.
        - exact SAB.
        - exact HP.
        - exact KEEP.
        - intros a' Ha' _. exact (KSSH a' Ha').
        - intros b x Hb Hx.
          assert (XB : 0 <= x < 2^64).
          { pose proof (A10 b Hb) as AB.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AB. lia. }
          split.
          + apply KBLK; [exact XB|]. exists b. split; [| exact Hx].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa. apply in_or_app. right. exact Hb.
          + destruct b as [[p|cls] A n].
            * cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in Hx.
              exact (ser_heapsh_keepA AI _ _ _ _ m m'' p A n x HP HAR
                       ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa; apply in_or_app; right; exact Hb) Hx).
            * cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in Hx.
              apply KFSH. exists cls, A, n. split; [| exact Hx].
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa. apply in_or_app. right. exact Hb. }
      split.
      { unfold shz0, u8ro in SZS |- *. rewrite N3 in SZS |- *.
        destruct SZS as (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros i Hi.
        rewrite <- (H i Hi). unfold mrd. rewrite repeat_length in Hi.
        assert (E : shadow_of (S_A F) + Z.of_nat i = shadow_of (S_A F + 8 * Z.of_nat i))
          by (rewrite A_serKkitA.kk_shad_add8; [reflexivity| rewrite HS; clear - A1; Z.div_mod_to_equations; lia| lia| lia]).
        rewrite E. rewrite (proj1 (KSSH (S_A F + 8 * Z.of_nat i) ltac:(rewrite HS; lia))). reflexivity. }
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in SWS |- *. exact (wr_at_transport psegs _ _ _ _ SWS WM). }
  Qed.

  (* ===================================================================== *)
  (** ** THE WRAPPER for K_INF / K_DEF                                     *)
  (* ===================================================================== *)
  Lemma ser_wrap_kA : ser_wrap_kA_stmt.
  Proof.
    intros kind KPC streamf KK BODY.
    intros F RNG d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc m AOK SM2 SM1 FP MC DI SC0 S1E SAB STOP SZS SWS Hi NTH SF -> HG -> _ -> -> -> -> FRM.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)) in MC.
    destruct MC as (LA & LBL & errv & MO).
    pose proof (BODY F RNG d s c i o n stream m LA LBL errv AOK FP MO DI SC0 S1E SAB Hi NTH SF) as B.
    assert (KR : 0 <= kind < 2^63) by (destruct KK as [[-> _]|[-> _]]; lia).
    eapply ser_frontA; [exact AOK| exact SM1| exact FP| exact MO| exact SC0| exact S1E| exact SAB| exact STOP| exact SZS|].
    intros m1 F0 w0 w1 w2 jk y1 y5 y6 y7 z12 z13 z14 z15 y16 y17 y28 y29 y30 y31 EF SC1 CF1 CSH1 SAV1.
    (* the body's return, through the epilogue *)
    assert (BK : forall (m' : mem) (fc' : bv 32) (q1 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q19 q20 q21 q22 q23 q24 q28 q29 q30 q31 : word),
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' ->
               kinvA AI (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)
                 (fkb1A F0 :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)
                 (ser_kwinA (ac_L F) (ac_lo F) (S_A F) (ac_sp F - 128) F0) (S_A F) (ac_sp F - 128) F0 (ac_lo F) (ARM_STACK_A - 128)
                 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 F0)) (-8) (-8) (-8) (-8) (-8) (-8) m1 m' stream ->
               evtF psegs RNG (ser_postA librep hp AI glob_shzA F RNG m stream d s ra (wz (ac_sp F)) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
                    (mkR q1 (wz (ac_sp F - 128)) gp (wz RATP_A) q5 q6 q7 (wz (ac_sp F)) (wz (ac_sp F - 128)) (wz 0) q11 q12 q13 q14 q15 q16 q17
                       (wz F0) q19 q20 q21 q22 q23 q24 (wz (shadow_of F0)) (wz F0) (wz SHB) q28 q29 q30 q31)
                    FR (wz A_SKH_REL) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs))).
    { intros m' fc' q1 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q19 q20 q21 q22 q23 q24 q28 q29 q30 q31 FRM' KI.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms' P; exact P].
      exact (ser_backA 0 F RNG d s c m LA LBL errv m1 m' F0 stream (-8) (-8) (-8) (-8) (-8) (-8) ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               q1 q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q19 q20 q21 q22 q23 q24 q28 q29 q30 q31 FR fc'
               AOK FP MO S1E SAB SZS SWS EF SAV1 KI FRM'). }
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntAW.ser_dispA _ RNG kind m1).
    - exact KR.
    - intros [E|E]; exfalso; destruct KK as [[K4 _]|[K3 _]]; lia.
    - intros E3. destruct KK as [[K4 _]|[_ HK]]; [lia|]. subst kind KPC.
      eapply B; [exact EF| exact SC1| exact CF1| exact CSH1| exact FRM| exact BK].
    - intros E4. destruct KK as [[_ HK]|[K3 _]]; [|lia]. subst kind KPC.
      eapply B; [exact EF| exact SC1| exact CF1| exact CSH1| exact FRM| exact BK].
    - intros KD. exfalso. destruct KK as [[K4 _]|[K3 _]]; lia.
  Qed.
End SerWrapA.

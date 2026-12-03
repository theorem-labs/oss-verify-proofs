(*                      (                      ;                   /       ;     , ICOPY's import chain): r2 edition
   D17b/DUA/Tr2/Zi/A_icwB =           's e12x base (          the 11-15         D17b/DUA/Zi/A_icwB.v through relabel_a1 +
   repath_a1), the counted rule file                                               (this header) and
                                           (     speed, proof text only): in nowinA, from its __asan_memset window on,
   the 8 mod facts are hidden in an opaque boxF and every lia is blia (lia; then with the mod facts back; then with
   every boxed fact back). NO STATEMENT CHANGED. The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image;             's board entry of       ):
                         the mover's twin          with the hand changes of                                   
   (1) a new section variable `jf` (the frame slot's eight bytes, never written by the original) and FRM2's first
       cell `CB 8 jf` (patched: C8 (wz pd));
   (2) the registers of the theorem's machine state (back from the state zalloc's hook): the original's;
   (3) `jf` handed to A_icwKitA.aicA_zamsA and A_icTailB.aicA_tail_ok.
   The variables s1j a4' a5' stay (A_icF r0's aicA_enter hands on three words, a3 a5 a6: none of them is in the
   state after the hook). The post is A_icwStmt r0's (the copy's distcode cell = rebase_dcA): this text never names
   it. pc-inflate's header: *)
(* pc-inflate            (       's ICOPY, layer 1): A_icwA.copy_walkA_ok past the state zalloc's hook when it
   GRANTED the copy C = A + 32 and the source has NO window:
   - the model: A_icModelA.icopy_k_runA, nothing logged, no tick; Z_OK with the source's state on the new block;
   - the machine: A_icF.aicA_zaC (K0) to the first memcpy, then A_icTailB.aicA_tail (the three memcpy calls and the
     fix-ups) with no new window;
   - the post: A_copyCS.copy_postA at A_icwStmt.icopy_bytesA.
   ZLIB 1.4 EDITION (            ,           ): the machine is A_icwKitA.aicA_zamsA (aicA_zaC, the NEW
   __asan_memset(copy, 0, 7176) call, aicA_ms: K0) to the first memcpy, then the 1.4 A_icTailB.aicA_tail; the frame's
   slot holds dest from the prologue on (no store into it after the hook); the state's cells are the 1.4 is_cellsA
   (whave, b2'); the section's context is the 1.4 copy_walkA_ok's (whave, b2', WHE; s1j a4' a5' from aicA_enter).
   The section's variables are copy_walkA_ok's context at that point, as Show printed it, with the names of AddrA /
   ABase put back where it printed set-16 image literals (no image literal is left); the theorem takes all of them
   (Proof using All), so A_icwA passes its context in order. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_zallocA ZLiftSplitA ShadowKitA A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_icStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_icF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_icwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi Require A_icModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_icTailA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_icTailB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_icwKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepLawsA.

Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
(** close a cell goal with a fact at the same address, up to ring arithmetic *)
Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by ring; exact X end end.

(** a cell run off the frame slot [sp - 112, sp - 104) survives zaC's store there *)
Lemma slot_cellsA : forall (m m' : word -> option byte) sp X cs n, rw_cells psegs m X cs ->
  munch [(sp - 112, sp - 104)] m m' -> wmono psegs m m' -> Z.of_nat (cells_size cs) = n ->
  (X + n <= sp - 112 \/ sp - 104 <= X) -> rw_cells psegs m' X cs.
Proof.
  intros m m' sp X cs n H MU WM N D. eapply rw_cells_transport; [exact H| exact MU| exact WM|].
  cbn [disjoint_from fst snd]. rewrite N. split; [lia| exact I].
Qed.

(** ... and a zero shadow range *)
Lemma slot_shz0A : forall (m m' : word -> option byte) sp P len, shz0 psegs m P len ->
  munch [(sp - 112, sp - 104)] m m' -> HIGHMEM_LO <= sp - 112 -> sp <= 2 ^ 47 ->
  0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2 ^ 47 -> shz0 psegs m' P len.
Proof.
  intros m m' sp P len H MU H1 H2 H3 H4 H5 H6.
  eapply (shz0_munch_amemA _ m m'); [exact H| exact MU| | exact H3| exact H4| exact H5| exact H6].
  apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. unfold amem_rng. lia.
Qed.

(** a shadow byte of the stack window [lo, sp) is off the tail's store: the stack below sp, the window's shadow above,
    the copy's z_stream, the copy's state *)
Lemma tail_out_shA : forall lo sp pd A a,
  HIGHMEM_LO <= lo -> lo + 8304 <= sp -> sp <= 2 ^ 47 -> sp mod 16 = 0 -> amem_rng pd 112 ->
  amem_rng A 7208 -> sp - 8304 <= a < sp - 4208 \/ sp - 112 <= a < sp ->
  outside [(sp - 112 - 4096, sp); (shadow_of (sp - 112 - 4096), shadow_of (sp - 112 - 4096) + 512); (pd, pd + 112);
           (A + 32, A + 32 + 7176)] (shadow_of a).
Proof.
  intros lo sp pd A a LO LS SH S16 PD AM R. unfold amem_rng, HIGHMEM_LO, SHB in *.
  cbn [outside fst snd]. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia.
  repeat split; try exact I; Z.div_mod_to_equations; lia.
Qed.

(* r2 (         ,     ): an opaque box that hides a fact from lia (whole-context lias expand every mod fact and
   case-split every disjunction in context) *)
Definition boxF (P : Prop) : Prop := P.
Ltac hideF H := let T := type of H in change (boxF T) in H.
(* lia; on failure with the boxed mod facts back; then with every boxed fact back *)
Ltac blia := first [ lia
                   | (repeat match goal with H : boxF (?a mod ?b = ?c) |- _ => change (a mod b = c) in H end; lia)
                   | (unfold boxF in *; lia) ].

Section IcwB.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable L : ABase.alayout.
  Variable RNG : footprint.
  Variable d : DS.
  Variable s : PStateA.
  Variables LB LBL : list ablk3.
  Variable FK : list ablock.
  Variable HA : Z → option Z.
  Variable m : mem.
  Variables ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word.
  Variable FR : bvmap 5 word.
  Variable fc : bv 32.
  Variables lo pv pd S W : Z.
  Variable z : zstrm.
  Variable st : inflate_state.
  Variables z0 z1 pdj b1 b2 b2' b3 b4 b5 wb : list byte.
  Variables opq mode wbits whave lc dc nx : Z.
  Variable HP : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m.
  Variable RV : AMalloc_iface.aresv_ok L RESV.
  Variable HCI : A_hookStmt.hook_ciA CI.
  Variable LREL : LibRepA.lbl_relA (d_blocks d) LBL.
  Variable AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d.
  Variable SCH : 0 <= d_sched32 d < 2 ^ 32.
  Variable AN0 : 0 <= d_alloc_n d.
  Variable AN2 : d_alloc_n d + 2 < 2 ^ 31.
  Variable CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d).
  Variable IDS : ids_ok (d_blocks d) (d_alloc_n d).
  Variable MI : mem_inv psegs m.
  Variable RT : RtCellsA.rt_cellsA m.
  Variable spZ : Z.
  Variable ST : stk psegs m lo spZ.
  Variable LOA : ATOP + 4096 <= lo.
  Variable LOH : 17594333495296 <= lo.
  (* the budget is stated as ICOPY_STK_A (112 + AFREE_STACK); the proofs split its numeric copy, a let *)
  Variable LOS0 : lo + A_icwStmt.ICOPY_STK_A <= spZ.
  Let LOS : lo + (112 + 8192) <= spZ := LOS0.
  Variable SPT : spZ <= ABase.al_top L.
  Variable SP16 : spZ mod 16 = 0.
  Variable SZ00 : stk_shz0 psegs m spZ A_icwStmt.ICOPY_STK_A.
  Let SZ0 : stk_shz0 psegs m spZ (112 + 8192) := SZ00.
  Variable RA2 : bv_unsigned ra mod 2 = 0.
  Variable FRM0 : frm0 fc.
  Variable U2 : In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L).
  Variable U1 : In [ABase.AMALLOC_PC] (ABase.al_U L).
  Variable UF : In [ABase.AFREE_PC; A_icStmt.A_IC_RA_ZF] (ABase.al_U L).
  Variable ZSC : rw_cells psegs m pv (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1).
  Variable PV0 : 0 < pv.
  Variable PV8 : pv mod 8 = 0.
  Variable SHZ : shz0 psegs m pv 112.
  Variable PVR : amem_rng pv 112.
  Variable PVI : AddrA.img_hi <= pv.
  Variable PVS : pv + 112 <= lo ∨ spZ <= pv.
  Variable OPQ : 0 <= opq < 2 ^ 64.
  Variable bP : ablk3.
  Variable HbP : In bP LB.
  Variable PB1 : ab3_addr bP <= pv.
  Variable PB2 : pv + 112 <= ab3_addr bP + ab3_size bP.
  Variable SSC : rw_cells psegs m S (A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5).
  Variable SHS : shz0 psegs m S 7176.
  Variable pS : aptrA.
  Variables AS nS : Z.
  Variable HSB : In (pS, AS, nS) LBL.
  Variable ES : S = AS + 32.
  Variable ESZ : S + 7176 <= AS + nS.
  Variable MR : 16180 <= mode <= 16211.
  Variable LCR : 0 <= lc < 2 ^ 64.
  Variable DCR : 0 <= dc < 2 ^ 64.
  Variable NXR : S + 1384 <= nx <= S + 1384 + 5776.
  Variable WR : 0 <= W < 2 ^ 64.
  Variable WINF : W ≠ 0 → 0 <= wbits <= 23 ∧ rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) wb] ∧ shz psegs m W (2 ^ wbits) ∧ (W + 2 ^ wbits <= S ∨ S + 7176 <= W) ∧ 0 <= whave <= 2 ^ wbits ∧ ∃ (p : aptrA) (A n : Z), In (p, A, n) LBL ∧ W = A + 32 ∧ W + 2 ^ wbits <= A + n.
  Variable PDC : rw_cells psegs m pd [CB 112 pdj].
  Variable PD8 : pd mod 8 = 0.
  Variable PD0 : 0 < pd.
  Variable SHD : shz0 psegs m pd 112.
  Variable PDR : amem_rng pd 112.
  Variable PDI : AddrA.img_hi <= pd.
  Variable PDS : pd + 112 <= lo ∨ spZ <= pd.
  Variable bD : ablk3.
  Variable HbD : In bD LB.
  Variable DB1 : ab3_addr bD <= pd.
  Variable DB2 : pd + 112 <= ab3_addr bD + ab3_size bD.
  Variable PDV : pd + 112 <= pv ∨ pv + 112 <= pd.
  Variable FSTK : rng RNG lo (ABase.al_top L - lo).
  Variable FSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo).
  Variable FIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
  Variable FIMGS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).
  Variable FPD : rng RNG pd 112.
  Variable FPDS : rng RNG (shadow_of pd) 14.
  Variable FPV : rng RNG pv 112.
  Variable FPVS : rng RNG (shadow_of pv) 14.
  Variable ISC : Inflate.inflateStateCheck st = false.
  Variable WBE : is_wbits st = wbits.
  Variable WHE : is_whave st = whave.
  Variable EW : is_window_blk st = None.
  Variable WEQ : W = 0 ↔ @None Prog.blk = None.
  Variable AL : 140735332483072 <= ATOP.
  Variable AH : ATOP <= 140737479966720.
  Variable TOP47 : ABase.al_top L <= 2 ^ 47.
  Variable NZP : Z.of_nat (nshz pv 112) = 14.
  Variable NZD : Z.of_nat (nshz pd 112) = 14.
  Variable A16S : AS mod 16 = 0.
  Variable ASHS : ABase.ablock_shadow m AS nS.
  Variable APS : bP.1.2 + bP.2 <= AS ∨ AS + nS <= bP.1.2.
  Variable ADS : bD.1.2 + bD.2 <= AS ∨ AS + nS <= bD.1.2.
  Variable GEO : A_icStmt.aicA_geo spZ lo pv pd.
  Variable FP0 : A_icStmt.aicA_fp RNG spZ pv pd.
  Variable BS : A_icStmt.aicA_blk RNG lo pv pd S.
  Variable m1 : mem.
  Variables s1j a4' a5' : word.
  Variable MU1 : munch [(spZ - 112, spZ)] m m1.
  Variable WM1 : wmono psegs m m1.
  Variable MI1 : mem_inv psegs m1.
  Variable RT1 : RtCellsA.rt_cellsA m1.
  Variable ST1 : stk psegs m1 lo (spZ - 112).
  Variable b : Prog.blk.
  Variable g : Z → Z.
  Variable d1 : DS.
  Variable st1 : PStateA.
  Variable RNG1 : footprint.
  Variable FPLE1 : ITreeAU2.fp_le RNG RNG1.
  Variables t0' t1' t2' a1' a2' a3'' a4'' a5'' a6'' a7'' t3' t4' t5' t6' : word.
  Variable m2 : mem.
  Variable p : aptrA.
  Variable ED1 : d1 = sd_alloc_n (sd_blocks d ([(b, (p, 32 + 1 * 7176))] ++ d_blocks d)) (m32 (d_alloc_n d + 1)).
  Variable EB : b = Z.to_N (d_alloc_n d).
  Variable A : Z.
  Variable HP2 : AHEAPa L RNG1 (psa_m st1) ([{| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A; ABase.ab_size := 32 + 1 * 7176 |}] ++ map to_ablock (LB ++ LBL) ++ FK) m2.
  Variable PSO : psa_so st1 = psa_so s.
  Variable AEF2 : aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d1.
  Variable MI2 : mem_inv psegs m2.
  Variable ST2 : stk psegs m2 lo (spZ - 112).
  Variable RT2 : RtCellsA.rt_cellsA m2.
  Variable HPR : A_hookStmt.hpresA CI (map to_ablock (LB ++ LBL) ++ FK) (spZ - 112) A_hookStmt.hook_XA m1 m2.
  Variable jf : list byte.
  Variable FRM2 : rw_cells psegs m2 (spZ - 112) [CB 8 jf; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
  Variable FP1 : A_icStmt.aicA_fp RNG1 spZ pv pd.
  Variable USP : bv_unsigned (wz spZ) = spZ.
  Variable KEEP2 : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a → ¬ A_copyCS.copyX pd a → m2 (wa a) = m (wa a) ∧ (wview psegs m (wa a) ≠ None → wview psegs m2 (wa a) ≠ None).
  Variable SZ020 : stk_shz0 psegs m2 spZ A_icwStmt.ICOPY_STK_A.
  Let SZ02 : stk_shz0 psegs m2 spZ (112 + 8192) := SZ020.
  Variable ZSC2 : rw_cells psegs m2 pv (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1).
  Variable SSC2 : rw_cells psegs m2 S (A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5).
  Variable PDC2 : rw_cells psegs m2 pd [CB 112 pdj].
  Variable SHZ2 : shz0 psegs m2 pv 112.
  Variable SHS2 : shz0 psegs m2 S 7176.
  Variable SHD2 : shz0 psegs m2 pd 112.
  Variable HDR : rw_cells psegs m2 A [C8 (wz (1 * 7176))].
  Variable body : list byte.
  Variable BODY : rw_cells psegs m2 (A + 32) [CB (7176%nat) body].
  Variable FRB : rng RNG1 A (32 + 1 * 7176).
  Variable FRBS : rng RNG1 (AsanEmbed.shad A) (AsanEmbed.shlen (32 + 1 * 7176 + 7)).
  Variable ABKC : ABase.ablk A (A + (32 + 1 * 7176)).
  Variable A16C : A mod 16 = 0.
  Variable ASHC : ABase.ablock_shadow m2 A (32 + 1 * 7176).
  Variable WINC : A_icwKitA.blk_winA RNG1 m2 A (32 + 1 * 7176).
  Variable WINP : A_icwKitA.blk_winA RNG1 m2 (ab3_addr bP) (ab3_size bP).
  Variable WIND : A_icwKitA.blk_winA RNG1 m2 (ab3_addr bD) (ab3_size bD).
  Variable WINS : A_icwKitA.blk_winA RNG1 m2 AS nS.
  Variable NEWB : ∀ bb : ablock, In bb (map to_ablock (LB ++ LBL) ++ FK) → ABase.ab_addr bb + ABase.ab_size bb <= A ∨ A + (32 + 1 * 7176) <= ABase.ab_addr bb.
  Variable APC : bP.1.2 + bP.2 <= A ∨ A + (32 + 1 * 7176) <= bP.1.2.
  Variable ADC : bD.1.2 + bD.2 <= A ∨ A + (32 + 1 * 7176) <= bD.1.2.
  Variable ASC : AS + nS <= A ∨ A + (32 + 1 * 7176) <= AS.
  Variable ABKC' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI <= A ∧ A + (32 + 1 * 7176) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS ∨ 17594333495296 <= A ∧ A + (32 + 1 * 7176) <= ATOP.
  Variable BC : A_icStmt.aicA_blk RNG1 lo pv pd (A + 32).
  Variable BS1 : A_icStmt.aicA_blk RNG1 lo pv pd S.
  Variable SCX : S + 7176 <= A + 32 ∨ A + 32 + 7176 <= S.
  Variable SHC : shz0 psegs m2 (A + 32) 7176.
  Variable NEWX : ∀ a : Z, A <= a < A + (32 + 1 * 7176) →¬ AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a.

  Theorem nowinA :
    implMDA RNG1
      (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => A_icModelA.icopy_k st (Some (b, g)) hk) d1)
      st1
      (A_copyCS.copy_postA AI (A_icwStmt.icopy_bytesA S W mode wbits whave lc dc nx opq z0 z1 b1 b2 b2' b3 b4 b5 wb)
         LibRepA.inf_blksA A_icwStmt.icopy_keepA 2 A_icwStmt.ICOPY_STK_A ra (wz spZ) gp (wz RATP_A)
         s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pd z st m)
      (MS (mkR (wz A_icStmt.A_IC_RA_ZA) (wz (spZ - 112)) gp (wz RATP_A) t0' t1' t2' s0 (wz S) (wz (A + 32))
               a1' a2' a3'' a4'' a5'' a6'' a7'' (wz 7176) (wz (pv + 72)) (wz (pv + 64)) (wz (pv + 80)) (wz SHB) (wz pd)
               (wz pv) (wz (shadow_of (pv + 72))) (wz (shadow_of (pv + 64))) (wz (shadow_of (pv + 80))) t3' t4' t5' t6')
          FR (wz A_icStmt.A_IC_RA_ZA) fc None m2 (seg_rom psegs)).
  Proof using All.
    (* ABKC' as copy_walkA_ok has it (the section names ABase's bounds) *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in ABKC'.
    assert (W0 : W = 0) by (apply (proj2 WEQ); reflexivity).
    assert (AHI : AddrA.img_hi <= A) by (clear - ABKC'; lia).
    assert (AAM : amem_rng A 7208) by (clear - ABKC' AH; unfold amem_rng, HIGHMEM_LO, SHB; lia).
    pose proof PDR as PDR'. unfold amem_rng, HIGHMEM_LO, SHB in PDR'.
    hide PVS. hide PDS. hide PDV. hide APS. hide ADS. hide APC. hide ADC. hide ASC. hide ABKC'. hide SCX. hide WINF.
    hide WEQ. hide PDR'.
    (* the model: no window, the copy is the source on the new block; nothing logged, no tick *)
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                    (fun hk : zhooks zghost => A_icModelA.icopy_k st (Some (b, g)) hk) d1 _ _ RNG1 st1 _ _
                    (A_icModelA.icopy_k_runA req_fa G0 st (Some (b, g)) _ _ _ []))).
    cbn [A_icModelA.ick_log A_icModelA.ick_res A_icModelA.ick_tick]. rewrite EW.
    cbn [zg_log zg_tick app rev].
    apply (implMDA_nolog_retA RESV). cbv beta iota.
    (* the cells zaC reads *)
    pose proof (proj1 (A_icTailA.zs_cellsA_split m2 pv _ _ _ _ _ _) ZSC2) as (_ & _ & ZS64).
    destruct (unglueA _ _ _ _ ZS64) as [Z64 Z72]. destruct (unglueA _ _ _ _ Z72) as [_ Z80].
    destruct (unglueA _ _ _ _ Z80) as [Z80' _]. clear ZS64 Z72 Z80.
    cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in Z80'.
    pose proof (proj1 (A_icTailA.is_cellsA_split m2 S _ _ _ _ _ _ _ _ _ _ _ _ _ _) SSC2) as (_ & _ & Q88 & _).
    pose proof BS1 as (S0P & S8 & SMR & _ & SLO & _).
    pose proof BC as (C0P & BC8 & CMR & _ & CLO & CPVX & CPDX & _).
    hide CPVX. hide CPDX.
    assert (SLH : HIGHMEM_LO <= spZ - 112 - 4096) by (clear - LOH LOS; unfold HIGHMEM_LO; lia).
    assert (SPH : spZ <= 2 ^ 47) by (clear - SPT TOP47; lia).
    (* __asan_memset's stack window below the frame: its shadow is zero; the copy passes its region check *)
    (* r2 (         ,     ): the mod facts out of the lias' sight from here on (blia takes them back on failure) *)
    hideF SP16. hideF RA2. hideF PV8. hideF PD8. hideF A16S. hideF A16C. hideF S8. hideF BC8.
    assert (SZ2' : stk_shz0 psegs m2 (spZ - 112) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK).
    { unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK. unfold stk_shz0 in SZ02.
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (112 + 8192))
                (112 + 8192)); [clear - LOH LOS; lia| clear - SPH; lia| clear - SPH; lia| clear - SPH; lia| clear - SPH; lia
                | exact SZ02]. }
    destruct (A_icwKitA.blk_win_asanA RNG1 m2 _ _ (A + 32) 7176 WINC ltac:(blia) ltac:(blia) ltac:(blia)) as [AWC2 SWC2].
    (* zlib 1.4: back from the hook, memset(copy, 0, 7176), the window test: at the first memcpy, the copy all zero *)
    eapply (A_icwKitA.aicA_zamsA RNG1 FR fc spZ lo pv pd S (A + 32) W wbits A_hookStmt.A_FA_ZALLOC opq _ m2 body jf
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [ exact GEO| exact FP1| exact BS1| exact BC| exact SCX| exact ST2| exact MI2| exact RT2| exact SZ2'
      | unfold A_icStmt.aicA_frame; exact FRM2| exact Z64| at_addr Z80'| exact SHZ2| exact Q88| exact SHS2
      | exact BODY| exact SHC| exact AWC2| exact SWC2| exact WR
      | unfold A_hookStmt.A_FA_ZALLOC; blia| unfold A_hookStmt.A_FA_ZALLOC; reflexivity| exact OPQ
      | intros X; exfalso; exact (X W0)| | intros X; exfalso; exact (X W0)].
    intros _ m3 t0x t1x t2x a3x a4x a5x a6x a7x t3x t4x t5x t6x MU3 WM3 MI3 RT3 ST3 SZ3 FRM3 BODY3.
    unfold A_icwKitA.aic_mswA in MU3.
    (* the facts the tail reads, at m3 *)
    assert (ZSC3 : rw_cells psegs m3 pv (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1)).
    { eapply (A_icwKitA.mset_cellsA m2 m3 spZ (A + 32) _ _ 112);
        [exact ZSC2| exact MU3| exact WM3| reflexivity| exact PVR| exact SLH| exact SPH| |].
      - unhide CPVX. exact CPVX.
      - clear - PVS LOS. unhide PVS. blia. }
    assert (PDC3 : rw_cells psegs m3 pd [CB 112 pdj]).
    { eapply (A_icwKitA.mset_cellsA m2 m3 spZ (A + 32) _ _ 112);
        [exact PDC2| exact MU3| exact WM3| reflexivity| exact PDR| exact SLH| exact SPH| |].
      - unhide CPDX. exact CPDX.
      - clear - PDS LOS. unhide PDS. blia. }
    assert (SSC3 : rw_cells psegs m3 S (A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)).
    { eapply (A_icwKitA.mset_cellsA m2 m3 spZ (A + 32) _ _ 7176);
        [exact SSC2| exact MU3| exact WM3| reflexivity| exact SMR| exact SLH| exact SPH| |].
      - unhide SCX. exact SCX.
      - clear - SLO LOS. blia. }
    assert (SHZ3 : shz0 psegs m3 pv 112).
    { eapply (A_icwKitA.mset_shz0A m2 m3 spZ (A + 32) pv 112 SHZ2 MU3 CMR SLH SPH SP16);
        [clear - PV0; blia| exact PV8| reflexivity| blia| exact PVR|].
      clear - PVS LOS. unhide PVS. blia. }
    assert (SHS3 : shz0 psegs m3 S 7176).
    { eapply (A_icwKitA.mset_shz0A m2 m3 spZ (A + 32) S 7176 SHS2 MU3 CMR SLH SPH SP16);
        [clear - S0P; blia| exact S8| reflexivity| blia| exact SMR|].
      clear - SLO LOS. blia. }
    assert (SHD3 : shz0 psegs m3 pd 112).
    { eapply (A_icwKitA.mset_shz0A m2 m3 spZ (A + 32) pd 112 SHD2 MU3 CMR SLH SPH SP16);
        [clear - PD0; blia| exact PD8| reflexivity| blia| exact PDR|].
      clear - PDS LOS. unhide PDS. blia. }
    assert (SHC3 : shz0 psegs m3 (A + 32) 7176).
    { eapply (A_icwKitA.mset_shz0A m2 m3 spZ (A + 32) (A + 32) 7176 SHC MU3 CMR SLH SPH SP16);
        [clear - C0P; blia| exact BC8| reflexivity| blia| exact CMR|].
      clear - CLO LOS. blia. }
    destruct (A_icwKitA.blk_win_asanA RNG1 m3 _ _ pv 112 (A_icwKitA.blk_win_wmA _ _ _ _ _ WINP WM3) PB1 PB2
                ltac:(blia)) as [AWP SWP].
    destruct (A_icwKitA.blk_win_asanA RNG1 m3 _ _ pd 112 (A_icwKitA.blk_win_wmA _ _ _ _ _ WIND WM3) DB1 DB2
                ltac:(blia)) as [AWD SWD].
    destruct (A_icwKitA.blk_win_asanA RNG1 m3 _ _ S 7176 (A_icwKitA.blk_win_wmA _ _ _ _ _ WINS WM3)
                ltac:(clear - ES; blia) ltac:(clear - ES ESZ; blia) ltac:(blia)) as [AWS SWS].
    destruct (A_icwKitA.blk_win_asanA RNG1 m3 _ _ (A + 32) 7176 (A_icwKitA.blk_win_wmA _ _ _ _ _ WINC WM3)
                ltac:(blia) ltac:(blia) ltac:(blia)) as [AWC SWC].
    (* the three memcpy calls and the fix-ups; no new window *)
    eapply (A_icTailB.aicA_tail_ok RNG1 FR fc spZ lo pv pd S (A + 32) W 0 wbits whave _ m3 z0 z1 pdj b1 b2 b2' b3 b4 b5 wb
              (repeat (Z_to_bv 8 0) 7176%nat) wb jf A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq mode lc dc nx ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              gp (wz RATP_A));
      [ exact GEO| exact FP1| exact BS1| exact BC| exact SCX| exact ST3| exact MI3| exact RT3| exact SZ3| exact FRM3
      | exact ZSC3| exact SHZ3| exact AWP| exact SWP| exact PDC3| exact SHD3| exact AWD| exact SWD
      | exact SSC3| exact SHS3| exact AWS| exact SWS| exact BODY3| exact SHC3| exact AWC| exact SWC
      | exact LCR| exact DCR| exact NXR| exact WR| blia| split; intros _; [exact W0| reflexivity]
      | intros X; exfalso; exact (X W0)| intros X; exfalso; exact (X eq_refl)| ].
    (* ===== the post: Z_OK, the copy on its new block ===== *)
    intros m4 MU4 WM4 MI4 ST4 SZ4 PDC4 CSC4 _.
    change (0 + A_icTailB.wlenA 0 wbits) with 0 in MU4.
    apply (A_icwKitA.munch_last_emptyA
             [(spZ - 112 - 4096, spZ); (shadow_of (spZ - 112 - 4096), shadow_of (spZ - 112 - 4096) + 512); (pd, pd + 112);
              (A + 32, A + 32 + 7176)] 0) in MU4.
    (* the heap: the grant joins the caller's blocks; zaC and the tail wrote client ranges only *)
    assert (HP3 : AHEAPa L RNG1 (psa_m st1)
                    ([OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                     ++ map to_ablock (LB ++ LBL) ++ FK) m3).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
      apply Forall_cons.
      { cbn [fst snd]. right; left.
        exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p)
                  A (32 + 1 * 7176)).
        split; [left; reflexivity| cbn; clear; blia]. }
      apply Forall_cons; [cbn [fst snd]; left; left; clear - LOA LOS SPH; blia|].
      apply Forall_cons; [| apply Forall_nil].
      cbn [fst snd]. right; right; left.
      unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite !Z.shiftr_div_pow2 by blia. clear - LOA LOS SPH SP16. Z.div_mod_to_equations. blia. }
    assert (HP4 : AHEAPa L RNG1 (psa_m st1)
                    ([OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A (32 + 1 * 7176)]
                     ++ map to_ablock (LB ++ LBL) ++ FK) m4).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HP3 MU4 WM4 _).
      apply Forall_cons; [cbn [fst snd]; left; left; clear - LOA LOS SPH; blia|].
      apply Forall_cons.
      { cbn [fst snd]. right; right; left.
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
        rewrite !Z.shiftr_div_pow2 by blia. clear - LOA LOS SPH SP16. Z.div_mod_to_equations. blia. }
      apply Forall_cons.
      { cbn [fst snd]. right; left. exists (to_ablock bD).
        split; [apply in_or_app; right; apply in_or_app; left; apply in_map; apply in_or_app; left; exact HbD|].
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size].
        unfold ab3_addr, ab3_size in DB1, DB2. clear - DB1 DB2. blia. }
      apply Forall_cons; [| apply Forall_nil].
      cbn [fst snd]. right; left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p)
                A (32 + 1 * 7176)).
      split; [left; reflexivity| cbn; clear; blia]. }
    (* the stack's zero shadow: [sp - 4240, sp - 4208) and [sp - 112, sp) from m2, the window between from the tail *)
    assert (OUT4 : forall a, spZ - 8304 <= a < spZ - 4208 \/ spZ - 112 <= a < spZ ->
              m4 (Mem.wa (shadow_of a)) = m3 (Mem.wa (shadow_of a))).
    { intros a Ha. apply (munch_keepA _ _ _ _ MU4).
      - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by blia. clear - Ha SPH LOH LOS. Z.div_mod_to_equations. blia.
      - unhide PDR'. eapply tail_out_shA; [exact LOH| | exact SPH| exact SP16| exact PDR| exact AAM| exact Ha].
        clear - LOS. blia. }
    assert (FIN : stk_shz0 psegs m4 spZ A_icwStmt.ICOPY_STK_A).
    { unfold stk_shz0, A_icwStmt.ICOPY_STK_A, A_hookStmt.HOOK_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK.
      unfold stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in SZ4. unfold stk_shz0 in SZ02.
      assert (X1 : shz0 psegs m4 (spZ - 8304) 4096).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepLawsA.shz0_keepK;
          [blia| clear - SP16; Z.div_mod_to_equations; blia| blia| | intros a Ha; apply OUT4; blia].
        eapply (A_icwKitA.mset_shz0A m2 m3 spZ (A + 32));
          [| exact MU3| exact CMR| exact SLH| exact SPH| exact SP16| blia| clear - SP16; Z.div_mod_to_equations; blia
           | reflexivity| blia| clear - LOH LOS SPH; unfold amem_rng, HIGHMEM_LO; blia| blia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (112 + 8192))
                  (112 + 8192)); [clear - LOH LOS; lia| clear - SPH; lia| clear - SPH; lia| clear - SPH; lia| clear - SPH; lia
                | exact SZ02]. }
      assert (X3 : shz0 psegs m4 (spZ - 112) 112).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiRepLawsA.shz0_keepK;
          [blia| clear - SP16; Z.div_mod_to_equations; blia| blia| | intros a Ha; apply OUT4; blia].
        eapply (A_icwKitA.mset_shz0A m2 m3 spZ (A + 32));
          [| exact MU3| exact CMR| exact SLH| exact SPH| exact SP16| blia| clear - SP16; Z.div_mod_to_equations; blia
           | reflexivity| blia| clear - LOH LOS SPH; unfold amem_rng, HIGHMEM_LO; blia| blia].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m2 (spZ - (112 + 8192))
                  (112 + 8192)); [clear - LOH LOS; lia| clear - SPH; lia| clear - SPH; lia| clear - SPH; lia| clear - SPH; lia
                | exact SZ02]. }
      replace (spZ - (112 + 8192)) with (spZ - 8304) by blia.
      replace (112 + 8192) with ((4096 + 4096) + 112) by blia.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
        [blia| blia| blia| clear - SP16; Z.div_mod_to_equations; blia| clear - SP16; Z.div_mod_to_equations; blia| blia| |].
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
          [blia| blia| blia| clear - SP16; Z.div_mod_to_equations; blia| clear - SP16; Z.div_mod_to_equations; blia| blia
          | exact X1|].
        replace (spZ - 8304 + 4096) with (spZ - 112 - 4096) by blia. exact SZ4.
      - replace (spZ - 8304 + (4096 + 4096)) with (spZ - 112) by blia. exact X3. }
    unfold A_icStmt.aicA_ret. intros y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31.
    unfold A_copyCS.copy_postA. cbv beta iota zeta. rewrite USP.
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
    do 14 eexists. exists FR, fc, m4, [(b, (p, 32 + 1 * 7176))], [(p, A, 32 + 1 * 7176)].
    split; [reflexivity|].
    split; [exact FRM0|].
    split; [rewrite ED1; reflexivity|].
    split; [rewrite ED1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by blia; blia|].
    split.
    { intros b' Hb'. cbn [map fst In] in Hb'. destruct Hb' as [<-|[]]. rewrite EB, ED1. cbn [d_alloc_n sd_alloc_n].
      rewrite m32_smallA by blia. rewrite Z2N.id by blia. blia. }
    split; [cbn [map fst]; constructor; [intros []| constructor]|].
    split; [cbn; repeat split|].
    split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP4).
      rewrite !map_app. cbn [map app]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
    split; [exact PSO|].
    split.
    { eapply aef_cells_munchA; [eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|]| exact MU4| exact WM4|].
      - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
        unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by blia.
        clear - HX LOA LOS AL AHI SP16. repeat split; try exact I; Z.div_mod_to_equations; blia.
      - intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
        unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by blia.
        clear - HX LOA LOS AL PDI AHI SP16. repeat split; try exact I; Z.div_mod_to_equations; blia. }
    split; [exact MI4|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HP HP4 RT)|].
    split; [exact ST4|].
    split; [exact FIN|].
    split.
    { (* the caller's client addresses off the copy's z_stream: kept; the stack's shadow is zero at both ends *)
      intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
      split; [| intros X; apply WM4, WM3, W2, X].
      pose proof (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as SPL.
      assert (NA : ~ (A <= a < A + (32 + 1 * 7176))) by (intros R; exact (NEWX a R HC)).
      assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
      destruct (Z_le_gt_dec (shadow_of (spZ - 4240)) a) as [L1|L1];
        [destruct (Z_lt_ge_dec a (shadow_of (spZ - 112))) as [L2|L2]|].
      - unfold stk_shz0, A_icwStmt.ICOPY_STK_A, A_hookStmt.HOOK_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK in FIN.
        unfold stk_shz0 in SZ0.
        assert (AI0 : AddrA.img_hi <= a < 2^64)
          by (unfold shadow_of, SHB in L1; rewrite Z.shiftr_div_pow2 in L1 by blia; clear - L1 Ha LOH LOS; Z.div_mod_to_equations;
              blia).
        rewrite (shz0_byteA m4 _ _ a FIN), (shz0_byteA m _ _ a SZ0); [reflexivity| | exact AI0| | exact AI0];
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.nshz_val by (clear - LOH LOS; lia);
          unfold shadow_of, SHB in L1, L2 |- *; rewrite !Z.shiftr_div_pow2 in L1, L2 |- * by (clear - L1; lia);
          clear - L1 L2 SP16 LOH LOS; Z.div_mod_to_equations; blia.
      - unfold shadow_of, SHB in L1, L2. rewrite !Z.shiftr_div_pow2 in L1, L2 by blia.
        transitivity (m3 (Mem.wa a)).
        + apply (munch_keepA _ _ _ _ MU4 Ha). cbn [outside fst snd]. unfold shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by blia. clear - SPL NA NP L1 L2 SP16 LOA LOS. repeat split; try exact I;
          Z.div_mod_to_equations; blia.
        + transitivity (m2 (Mem.wa a)); [| exact E2]. apply (munch_keepA _ _ _ _ MU3 Ha). cbn [outside fst snd].
          unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by blia.
          clear - SPL NA L1 L2 SP16 LOA LOS. repeat split; try exact I; Z.div_mod_to_equations; blia.
      - unfold shadow_of, SHB in L1. rewrite !Z.shiftr_div_pow2 in L1 by blia.
        transitivity (m3 (Mem.wa a)).
        + apply (munch_keepA _ _ _ _ MU4 Ha). cbn [outside fst snd]. unfold shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by blia. clear - SPL NA NP L1 SP16 LOA LOS. repeat split; try exact I;
          Z.div_mod_to_equations; blia.
        + transitivity (m2 (Mem.wa a)); [| exact E2]. apply (munch_keepA _ _ _ _ MU3 Ha). cbn [outside fst snd].
          unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by blia.
          clear - SPL NA L1 SP16 LOA LOS. repeat split; try exact I; Z.div_mod_to_equations; blia. }
    split; [cbv [Z_OK]; blia|].
    split; [reflexivity|].
    split.
    { cbn [map fst]. unfold LibRepA.inf_blksA. cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_self_blk iset_reqwrap iset_reqbits]. rewrite EW.
      cbn [LibRepA.oblkA]. apply Permutation_refl. }
    split.
    { unfold A_icwStmt.icopy_bytesA. exists (p, A, 32 + 1 * 7176), (A + 32), 0.
      split; [cbn [is_self_blk is_reqwrap is_reqbits iset_self_blk iset_reqwrap iset_reqbits LibRepA.bmapA app]; rewrite N.eqb_refl; reflexivity|].
      split; [unfold ab3_addr, A_hookStmt.HOOK_HDR_A; reflexivity|].
      split; [unfold ab3_addr, ab3_size; cbn [fst snd]; clear; blia|].
      split; [pose proof BC as (_ & _ & _ & _ & _ & _ & BCD & _); exact BCD|].
      split; [cbn [is_window_blk iset_self_blk iset_reqwrap iset_reqbits]; rewrite EW; exact eq_refl|].
      split; [split; intros _; [exact W0| reflexivity]|].
      split; [exact CSC4|]. split; [exact PDC4|]. intros X; exfalso; exact (X eq_refl). }
    exists b, None. split; [split; intros _; [exact EW| reflexivity]|].
    left. split; [reflexivity|].
    unfold iset_window_blk, iset_self_blk. cbn. rewrite EW. reflexivity.
  Qed.
End IcwB.
(* the section's variables: generated by pc-inflate's                       from a Show of the context *)

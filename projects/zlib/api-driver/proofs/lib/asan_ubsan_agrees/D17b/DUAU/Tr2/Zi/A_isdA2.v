(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   PATHS (             ,                      ): the Both package's AU21e.LibA.Shadow / AU21e.Spec.AsanEmbed are      's LibA.Shadow / Spec.AsanEmbed (definitions identical); AU21e.LibA.StepF stays (placed there); paths only.
   SPEED (             ,                      ,     proof only,          's edit of the green ASan twin carried word for word): the LEN block's lia over NSP alone (twin l.528-529; my round b9: 18.7 s user). *)
(*                             (      ): over                                                              2 border Require(s) re-pointed at the twin's D17b/ texts, 11 line(s) changed; nothing else differs *)
(* BOTH-image text                       (mmap-port,           ; my owner row): the both twin of the ASan
   DUA/Zi/A_isdA2.v, whose header follows. Module paths moved to Both where the both text exists
   (                 ); judged by hand: the stack budget below sp, 240 on ASan, is 256 on both (the both
   A_isdF re-states it: 80 + Both CkAIface.CK_ADLER32Z_STACK = 80 + 176); 4 such place(s) here. *)
(*         (ASan arm 16's contract A_irwStmt.inflateSetDictionary_stmtA r2, r0           ;          ): case W, the
   window PRESENT (U's isd_case_win): the checks pass, updatewindow copies the dictionary into the window (no hook),
   havedict = 1, Z_OK.
   - the machine: A_isdF's checks, then isdA_body_raw (wrap = 0, mode <> DICT) or isdA_body_dict (mode = DICT, the ids
     equal), then A_isdRunA.isd_win_tailA (laid auwA_enterW / auwA_from_win, then isdA_uw_ok);
   - the model: ZiSetdictU.isd_run_win; the twin's run by ZSeqSD.SEQ_inflateSetDictionary; A_isdKit2A.isd_corrA
     relates UWK's result to the machine's uw_out;
   - the post: the heap by AI_frame over the writes (the stack, the memcpy window's shadow, the struct's two ranges,
     the window), the client frame (the memcpy window's shadow is zero before and after), the representation by
     A_isdKit2A.isd_rep_winA, CAR by InflateCarrier.car_setdict. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateCarDef
  InflateCarrier ModelRel.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAShadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdKit2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdRunA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isdA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSetdictKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZSeqSD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Ltac hideW H := let T := type of H in change (id T) in H.
Local Ltac unhideW H := unfold id in H.
Local Ltac djW := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].

(** a slice's shadow from its bytes one by one *)
Lemma shz0_of_zeroW : forall (m : mem) P len, 0 <= P -> 0 < len -> P + len <= 2^47 ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) -> m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = Some (Z_to_bv 8 0)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len.
Proof.
  intros m P len P0 L0 PH Z0. unfold shz0, u8ro, bytes_at. rewrite repeat_length.
  assert (B : 0 <= shadow_of P /\ shadow_of P + Z.of_nat (nshz P len) <= 2^64).
  { unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  split; [lia|]. split; [lia|]. intros i Hi. rewrite nth_error_repeat by lia.
  unfold mrd. rewrite (Z0 (shadow_of P + Z.of_nat i)) by lia. reflexivity.
Qed.

(** the shadow of an aligned slice apart from the memcpy window below inflateSetDictionary's frames *)
Lemma sh_apartW : forall SP lo P n, 0 <= P -> P mod 8 = 0 -> 0 < n -> (P + n <= lo \/ SP <= P) -> lo + 4320 <= SP ->
  0 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P n) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (SP - 4288) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (SP - 192) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P.
Proof.
  intros SP lo P n P0 P8 N0 A LOS L0. unfold nshz, shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Section IsdW.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variables (L : alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock)
            (HA : Z -> option Z) (m : mem)
            (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (FR : bvmap 5 word) (fc : bv 32) (lo pv dp : Z) (dc : list Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state).
  Hypothesis PRE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ISDW_STACK_A.
  Hypothesis SR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z ist.
  Hypothesis APT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist lo sp.
  Hypothesis FPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist.
  Hypothesis BY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes dc).
  Hypothesis BR : Forall (fun b => 0 <= b < 256) dc.
  Hypothesis DL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc < 2^31.
  Hypothesis DP0 : 0 < dp.
  Hypothesis DBLK : exists b, In b (LB ++ LBL) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b <= dp /\ dp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b.
  Hypothesis DAP : dp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc <= lo \/ bv_unsigned sp <= dp.
  Hypothesis DX : forall a, dp <= a < dp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc ->
    ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist) a.
  Hypothesis SLD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.slice_okIA RNG m dp (Z.max 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc)).
  Hypothesis CAR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR ist.

  Definition isd_goalW : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate.inflateSetDictionary_m hk ist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 z) dc) d) s
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.isdw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz dp) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength dc)) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.A_INFLATESETDICTIONARY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  Lemma isd_case_winA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_pass ist dc -> forall wb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk ist = Some wb -> isd_goalW.
  Proof.
    intros P wb WBI. unfold isd_goalW.
    destruct (isd_openA AI RESV L RNG d s LB LBL FK HA m ra sp tp fc lo pv z ist PRE SR APT FPS CAR)
      as (s' & S & W & h & AS & nS & ipad & SQR & SAt & GEO & FP & IPRE & WAP & INS & AS1 & AS2).
    pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.
    pose proof (seq_coreA _ _ SQ) as (EM & EW & EWB & ESB & EWBI & EWS & EWH & EWN & EHD).
    pose proof (ZiRepLawsA.SEQ_ids ist s' SQ) as (ESB' & EWB' & EHD').
    pose proof (car_factsA _ CAR) as (WR & WB15 & WBX & WRB).
    pose proof SAt as (ZS & GZ & SC & LE & WK & CO & WI & RG & BL & WRb & APt & IV & SHs).
    pose proof IV as (S16 & SI & SH47 & SAM & PVI & PVM & WEQ & WIV & WSZ & WHN & WIN).
    assert (WNZ : W <> 0) by (clear - WEQ EWB WBI; intros W0; apply WEQ in W0; rewrite EWB, WBI in W0; discriminate).
    destruct (WIV WNZ) as (WB23 & WLEN & W16 & WIM & WT & WAMW).
    assert (CHK : Inflate.inflateStateCheck ist = false).
    { clear - EM RG. pose proof RG as RG0. destruct RG0 as (MR0 & _).
      unfold Inflate.inflateStateCheck. rewrite <- EM. apply orb_false_iff. split; apply Z.ltb_ge; lia. }
    pose proof SQ as SQ0.
    destruct SQ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WDW0 & _).
    destruct WDW0 as (_ & _ & WHI & WNI & _).
    assert (WB8 : 8 <= is_wbits ist).
    { clear - P WRB WBX. destruct P as (_ & WDI & _). destruct WDI as [W0'|MD'].
      - exact (WRB W0').
      - destruct WBX as [(_ & HM)|X]; [| lia]. exfalso. rewrite MD' in HM. unfold DICT, HEAD, BAD, SYNC in HM. lia. }
    (* the model: ist's run and the twin's, related *)
    assert (P' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_pass s' dc).
    { clear - P EM EW SQ. destruct P as (C & WDI & CKI). split; [unfold Inflate.inflateStateCheck in *; rewrite EM; exact C|].
      split; [rewrite EW, EM; exact WDI|].
      intros MD'. rewrite EM in MD'. rewrite (InflateIeq.SEQ_dict_check _ _ SQ MD'). exact (CKI MD'). }
    pose proof (ZSeqSD.SEQ_inflateSetDictionary req_fa G0 G0 ist s' (mkZCall [] 0 z) dc SQ (InflateIeq.SEQ_dict_check _ _ SQ)
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as SR2.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_run_win req_fa G0 ist (mkZCall [] 0 z) dc _ wb P WBI) in SR2.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_run_win req_fa G0 s' (mkZCall [] 0 z) dc _ wb P' ltac:(rewrite EWB; exact WBI)) in SR2.
    cbn [ModelRel.mrel ModelRel.st_rel fst snd] in SR2. destruct SR2 as ((_ & SQ') & _).
    pose proof (InflateCarrier.car_setdict _ (hooksD req_fa G0) ist (mkZCall [] 0 z) dc _ _ _ _ BR
                  ltac:(clear - DL; unfold zlength in *; lia)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_run_win req_fa G0 ist (mkZCall [] 0 z) dc
                     (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) wb P WBI) CAR) as CAR'.
    apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0 _ d _ _ RNG s _ _
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_run_win req_fa G0 ist (mkZCall [] 0 z) dc _ wb P WBI))).
    cbn [zg_log zg_tick rev].
    (* the facts of the prologue *)
    pose proof PRE as (HP & RV0 & HCI & LREL & AEF & SCH & AN0 & AN1 & CFG & IDS & MI & RT & ST & LOA & LOH & LOS & SPT
                       & SP16 & SZ0 & TP & RA2 & FRM & FSTK & FSTKS & FIMG & FIMGS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    unfold A_irwStmt.ISDW_STACK_A, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK
      in LOS, SZ0.
    replace (80 + 112 + (32 + 4096)) with 4320 in LOS, SZ0 by (clear; lia).
    unfold HIGHMEM_LO in LOH. unfold ATOP_MAX in AH.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
    (* the dictionary's block, the state's, the window's *)
    pose proof DBLK as (bd & INd & D1 & D2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (to_ablock bd) HP
                  ltac:(apply in_or_app; left; apply in_map; exact INd)) as (DB1 & DB2 & DB3).
    destruct bd as [[pbd Abd] nbd]. unfold ab3_addr, ab3_size in D1, D2. cbn in DB1, DB2, DB3. cbn [fst snd] in D1, D2.
    unfold zlength in DL, D2, DAP.
    destruct BL as (GS & GW). destruct GS as ([[pS AS0] nS0] & LS & ES & ESZ). cbn [fst snd ZRepA.hka_hdr] in ES, ESZ.
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ESZ.
    unfold ZRepA.ogrant_atA in GW. rewrite EWB, WBI in GW. destruct GW as ([[pW AW] nW] & LW & EW1 & EW2).
    cbn [fst snd] in EW1, EW2. rewrite WLEN in EW2.
    assert (LS' : LibRepA.bmapA (d_blocks d) LBL (is_self_blk ist) = Some (pS, AS0, nS0)) by (rewrite <- ESB; exact LS).
    (* the arithmetic, each fact from its own premises *)
    assert (P2 : 256 <= 2 ^ is_wbits s' <= 32768).
    { clear - WB8 WB15 EWBI. rewrite EWBI. split; [change 256 with (2 ^ 8)| change 32768 with (2 ^ 15)];
        apply Z.pow_le_mono_r; lia. }
    assert (SST : S + 7176 <= bv_unsigned sp - 4320 \/ bv_unsigned sp <= S) by (clear - G13 LOS; lia).
    assert (WST : W + 2 ^ is_wbits s' <= bv_unsigned sp - 4320 \/ bv_unsigned sp <= W)
      by (clear - WAP WNZ WLEN LOS; specialize (WAP WNZ); rewrite WLEN in WAP; lia).
    assert (DST : dp + Z.of_nat (length dc) <= bv_unsigned sp - 4320 \/ bv_unsigned sp <= dp) by (clear - DAP LOS; lia).
    assert (PST : pv + 112 <= bv_unsigned sp - 4320 \/ bv_unsigned sp <= pv) by (clear - G8 LOS; lia).
    assert (SWA : W + 2 ^ is_wbits s' <= S \/ S + 7176 <= W).
    { clear - APt WNZ WLEN. destruct APt as (_ & APW). destruct (APW WNZ) as (_ & X). rewrite WLEN in X.
      unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in X. lia. }
    assert (PWA : pv + 112 <= W \/ W + 2 ^ is_wbits s' <= pv).
    { clear - APt WNZ WLEN. destruct APt as (_ & APW). destruct (APW WNZ) as (X & _). rewrite WLEN in X. lia. }
    assert (PSA : pv + 112 <= S \/ S + 7176 <= pv) by (clear - G15; lia).
    assert (SAMu : (0 <= S /\ S + 7176 <= 2147450880) \/ (17594333495296 <= S /\ S + 7176 <= 2^47))
      by (clear - G12; unfold amem_rng, HIGHMEM_LO, SHB in G12; lia).
    assert (PAMu : (0 <= pv /\ pv + 112 <= 2147450880) \/ (17594333495296 <= pv /\ pv + 112 <= 2^47))
      by (clear - G7; unfold amem_rng, HIGHMEM_LO, SHB in G7; lia).
    assert (WAMu : (0 <= W /\ W + 2 ^ is_wbits s' <= 2147450880) \/ (17594333495296 <= W /\ W + 2 ^ is_wbits s' <= 2^47))
      by (clear - WAMW WLEN; rewrite WLEN in WAMW; unfold amem_rng, HIGHMEM_LO, SHB in WAMW; lia).
    assert (DXS : Z.of_nat (length dc) = 0 \/ dp + Z.of_nat (length dc) <= S \/ S + 7176 <= dp).
    { destruct (Z.eq_dec (Z.of_nat (length dc)) 0) as [Z0|ZP]; [left; exact Z0| right].
      apply (A_isdKit2A.apart_of_pointwiseI dp (Z.of_nat (length dc)) S 7176); [clear - ZP; lia| clear; lia|].
      intros x Hx Hs. apply (proj2 (DX x ltac:(clear - Hx; unfold zlength; lia))).
      exists (is_self_blk ist), (pS, AS0, nS0). split; [left; reflexivity|]. split; [exact LS'|].
      unfold ab3_addr, ab3_size. cbn [fst snd]. clear - Hs ES ESZ. lia. }
    assert (DXW : Z.of_nat (length dc) = 0 \/ dp + Z.of_nat (length dc) <= W \/ W + 2 ^ is_wbits s' <= dp).
    { destruct (Z.eq_dec (Z.of_nat (length dc)) 0) as [Z0|ZP]; [left; exact Z0| right].
      apply (A_isdKit2A.apart_of_pointwiseI dp (Z.of_nat (length dc)) W (2 ^ is_wbits s')); [clear - ZP; lia| clear - P2; lia|].
      intros x Hx Hs. apply (proj2 (DX x ltac:(clear - Hx; unfold zlength; lia))).
      exists wb, (pW, AW, nW). split; [unfold LibRepA.inf_blksA; rewrite WBI; right; left; reflexivity|].
      split; [exact LW|]. unfold ab3_addr, ab3_size. cbn [fst snd]. clear - Hs EW1 EW2. lia. }
    (* the window's slice facts *)
    pose proof FPS as (_ & FPB).
    destruct (FPB wb (pW, AW, nW) ltac:(unfold LibRepA.inf_blksA; rewrite WBI; right; left; reflexivity) LW
                W (2 ^ is_wbits s') ltac:(unfold ab3_addr; cbn [fst snd]; clear - EW1; lia)
                ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; clear - EW1 EW2; lia) ltac:(clear - P2; lia))
      as (WSZ0 & WAW & WRG & WSR).
    assert (W8 : (W + 2 ^ is_wbits s') mod 8 = 0).
    { clear - W16 WB8 EWBI. replace (is_wbits s') with ((is_wbits s' - 3) + 3) by lia.
      rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8.
      rewrite Z.add_mod, Z.mod_mul by lia.
      replace (W mod 8) with 0 by (Z.div_mod_to_equations; lia). reflexivity. }
    (* the dictionary's facts at m *)
    assert (CB0 : CkAShadow.ck_buf RNG m dp dc).
    { apply A_isdA1.ck_buf_ofI; [exact BY| exact BR| clear - DP0; lia| clear - D2 DB3 AH; lia| | |].
      - intros Hn. destruct (SLD dp (Z.of_nat (length dc)) ltac:(clear; lia) ltac:(clear; unfold zlength; lia)
                               ltac:(clear - Hn; lia)) as (SZ & _). exact SZ.
      - destruct (Z.lt_ge_cases 0 (Z.of_nat (length dc))) as [Lp|L0].
        + destruct (SLD dp (Z.of_nat (length dc)) ltac:(clear; lia) ltac:(clear; unfold zlength; lia) Lp)
            as (_ & _ & RG' & _). exact RG'.
        + replace (Z.of_nat (length dc)) with 0 by (clear - L0; lia).
          destruct (SLD dp 1 ltac:(clear; lia) ltac:(clear; unfold zlength; lia) ltac:(clear; lia)) as (_ & _ & RG' & _).
          eapply rng_sub; [exact RG'| clear; lia| clear; lia].
      - intros Hn. destruct (SLD dp (Z.of_nat (length dc)) ltac:(clear; lia) ltac:(clear; unfold zlength; lia)
                               ltac:(clear - Hn; lia)) as (_ & _ & _ & WS'). exact WS'. }
    hideW G7. hideW G8. hideW G12. hideW G13. hideW G15. hideW DAP. hideW DXS. hideW DXW. hideW WBX. hideW APt.
    hideW WSZ. hideW IV. hideW WHN. hideW WIN. hideW WIV. hideW WEQ. hideW P. hideW P'. hideW SQ. hideW SQ'. hideW SAt.
    hideW ZS. hideW SC. hideW LE. hideW WK. hideW CO. hideW WI. hideW RG. hideW WRb. hideW SHs. hideW SST. hideW WST.
    hideW DST. hideW PST. hideW SWA. hideW PWA. hideW PSA. hideW SAMu. hideW PAMu. hideW WAMu. hideW WAP. hideW GEO.
    hideW FP. hideW IPRE. hideW CAR. hideW CAR'. hideW WRB. hideW CB0.
    (* the machine, to the checks' end *)
    apply A_zallocA.implMDA_prefix.
    rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
    unfold A_irwStmt.A_INFLATESETDICTIONARY. change AddrAU.f_inflateSetDictionary with A_ISD.
    eapply (isdA_checks RNG FR fc SP lo pv S _ m dp (zlength dc) ZA0 ZF0 (is_mode s') (is_last s' mod 2^32) (is_wrap s')
              (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad);
      [exact GEO| exact FP| exact IPRE| clear - DP0 D2 DB3 AH; lia|].
    intros m1 junk y14 y15 y16 y17 POST1.
    pose proof POST1 as (MU1 & WM1 & MI1 & RT1 & ST1 & FR1 & ZC1 & HC1 & SZP1 & SZS1).
    assert (PVR : 0 <= pv /\ pv + 112 <= 2^47) by (unhideW PAMu; clear - PAMu; lia).
    assert (SR47 : 0 <= S /\ S + 7176 <= 2^47) by (unhideW SAMu; clear - SAMu; lia).
    assert (WR47 : 0 <= W /\ W + 2 ^ is_wbits s' <= 2^47) by (unhideW WAMu; clear - WAMu; lia).
    assert (KEEP1 : forall x, 0 <= x < 2^64 -> (x < SP - 256 \/ SP <= x) -> m1 (Mem.wa x) = m (Mem.wa x))
      by (intros x Hx Ho; apply (A_pureA.munch_atP _ m m1 x MU1); [exact Hx| cbn [outside]; split; [clear - Ho; lia| exact I]]).
    assert (CB1 : CkAShadow.ck_buf RNG m1 dp dc).
    { unhideW CB0. unhideW DST. eapply (ck_buf_atI RNG m m1 dp dc _ lo CB0 MU1);
        [ cbn [CkAShadow.wabove]; split; [clear - LOS; lia| exact I]
        | cbn [disjoint_from]; split; [clear - DST; lia| exact I]
        | clear - D2 DB3 AH; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH; clear - LOH; lia]. }
    (* the body: to updatewindow's entry *)
    eapply (isd_to_uwA RNG FR fc SP lo pv S _ m1 junk dp dc (is_mode s') (is_last s' mod 2^32) (is_wrap s')
              (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad);
      [ exact GEO| exact FP| eapply A_isdA1.isd_bpre_ofA; [exact POST1| exact IPRE| rewrite EW; clear - WR; lia]
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH; clear - LOH; lia
      | eapply rng_sub; [exact FSTK| clear; lia| clear - LOS SPT; lia]
      | clear - DP0; lia| clear - DL; lia| clear - D2 DB3 AH; lia| unhideW DAP; exact DAP| exact CB1
      | unhideW P'; destruct P' as (_ & WDI & _); exact WDI
      | intros MD'; rewrite (A_isdA1.isd_adlerA dc BR); unhideW P'; destruct P' as (_ & _ & CKI); exact (CKI MD')
      | ].
    intros m2 z5 z6 z7 z9 z13 z14 z15 z16 z17 z18 z22 z23 z28 z29 z30 z31 MU2 WM2 MI2 RT2 ST2 FR2 HC2 SZS2.
    assert (MU12 : munch [(SP - 256, SP)] m m2).
    { eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]].
      intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & _). split; [clear - H1; lia| exact I]. }
    assert (WM12 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    assert (KEEP2 : forall x, 0 <= x < 2^64 -> (x < SP - 256 \/ SP <= x) -> m2 (Mem.wa x) = m (Mem.wa x))
      by (intros x Hx Ho; apply (A_pureA.munch_atP _ m m2 x MU12); [exact Hx| cbn [outside]; split; [clear - Ho; lia| exact I]]).
    assert (SHK2 : forall a, 0 <= a < 2^47 -> m2 (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))).
    { intros a Ha. pose proof (A_pureA.shadow_belowP a Ha) as SB'. unfold HIGHMEM_LO in SB'.
      apply KEEP2; [clear - SB'; lia| clear - SB' LOH LOS; lia]. }
    assert (AG2 : forall A n, 0 <= A -> A + n <= 2^64 -> (A + n <= SP - 256 \/ SP <= A) ->
              ZiRepLawsA.agree_on m m2 A (A + n))
      by (intros A n H0 H1 H2 x Hx; apply KEEP2; [clear - H0 H1 Hx; lia| clear - H2 Hx; lia]).
    (* the tail's facts at m2 *)
    assert (SZW2 : stk_shz0 psegs m2 (SP - 192) AM_STK).
    { unfold stk_shz0 in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      eapply shz0_keep_allR; [clear - LOS LOH; lia| clear; lia| clear - G3; lia| | exact SHK2].
      eapply (ShadowKitA.shz0_sub psegs m (SP - 4320) 4320);
        [clear - LOS LOH; lia| clear; lia| clear; lia| clear; lia| clear - G3; lia| exact SZ0]. }
    assert (PS2 : rw_cells psegs m2 (pv + 56) [C8 (wz S)]).
    { unhideW ZS. pose proof ZS as (ZS56 & _). eapply ZiRepLawsA.rw_cells_keepK; [exact ZS56|].
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
      apply AG2; [clear - PVR; lia| clear - PVR; lia| unhideW PST; clear - PST; lia]. }
    assert (SZP2 : shz0 psegs m2 pv 112).
    { unhideW SHs. destruct SHs as (SZP0 & _). eapply shz0_keep_allR; [clear - PVR; lia| clear; lia| clear - PVR; lia
                                                                     | exact SZP0| exact SHK2]. }
    assert (SC2 : A_updwinStmt.uw_blk m2 S (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') W).
    { unhideW SC. unhideW WRb. destruct WRb as (WS & _).
      unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WS.
      pose proof (uw_cellsA_ofA m S pv W _ SC ltac:(clear - SR47; lia) ltac:(clear - SR47; lia) WS) as UC0.
      cbn [is_wbits is_wsize is_whave is_wnext iset_head] in UC0.
      destruct UC0 as (UC0a & UC0b). unhideW SST. split.
      - eapply ZiRepLawsA.rw_cells_keepK; [exact UC0a|]. unfold A_updwinStmt.uw_cells.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        apply AG2; [clear - SR47; lia| clear - SR47; lia| clear - SST; lia].
      - eapply ZiRepLawsA.rw_cells_keepK; [exact UC0b|].
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
        apply AG2; [clear - SR47; lia| clear - SR47; lia| clear - SST; lia]. }
    assert (WC2 : rw_cells psegs m2 W [CB (Z.to_nat (2 ^ is_wbits s'))
                                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.win_bytes (2 ^ is_wbits s') (arr_get (is_window s')))]).
    { unhideW WI. unhideW WRb. destruct WRb as (_ & WW & _). pose proof (WI WNZ) as WC0. pose proof (WW WNZ) as WW0.
      rewrite WLEN in WC0, WW0.
      pose proof (win_rw_ofA m W _ _ WC0 WW0 ltac:(clear - WR47; lia) ltac:(clear - WR47; lia) ltac:(clear - P2; lia))
        as WC1.
      eapply ZiRepLawsA.rw_cells_keepK; [exact WC1|]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - P2; lia).
      apply AG2; [clear - WR47; lia| clear - WR47; lia| unhideW WST; clear - WST; lia]. }
    assert (BY2 : bytes_at psegs m2 dp (Stdio.to_bytes dc)).
    { eapply ZiRepLawsA.bytes_keepK; [exact BY|]. unfold Stdio.to_bytes. rewrite length_map.
      apply AG2; [clear - DP0; lia| clear - D2 DB3 AH; lia| unhideW DST; clear - DST; lia]. }
    assert (SZ0W2 : shz0 psegs m2 W (2 ^ is_wbits s')).
    { eapply shz0_keep_allR; [clear - WR47; lia| clear - P2; lia| clear - WR47; lia| | exact SHK2].
      apply shz_shz0A; [exact WSZ0| exact W8| clear - WR47; lia| clear - P2; lia]. }
    assert (TP2 : isdA_tpre m2 lo SP pv S junk ra s0 s1 s2 s3 s4 s5 s6 s7 (is_mode s') (is_last s' mod 2^32) (is_wrap s')
                    (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad).
    { unhideW IPRE. destruct IPRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MR & WR' & LR & HR & FLR & DMR & CKR).
      unfold isdA_tpre. split; [exact ST2|]. split; [exact MI2|]. split; [exact FR2|]. split; [exact HC2|].
      split; [exact SZS2|]. split; [clear - MR; lia|]. exact (conj WR' (conj LR (conj HR (conj FLR (conj DMR CKR))))). }
    eapply (isd_win_tailA RNG FR fc SP lo pv S _ m2 junk (is_mode s') (is_last s' mod 2^32) (is_wrap s')
              (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad
              (is_wbits s') (is_wsize s') (is_whave s') (is_wnext s') W (dp + Z.of_nat (length dc)) (Z.of_nat (length dc))
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.win_bytes (2 ^ is_wbits s') (arr_get (is_window s'))) (Stdio.to_bytes dc));
      [ exact GEO| exact FP| clear - LOS; lia| exact LOH| eapply rng_sub; [exact FSTK| clear; lia| clear - LOS SPT; lia]
      | exact TP2| exact RT2| exact SZW2| exact PS2| exact SZP2| exact SC2| exact WC2
      | replace (dp + Z.of_nat (length dc) - Z.of_nat (length dc)) with dp by (clear; lia); exact BY2
      | unfold Stdio.to_bytes; rewrite length_map; reflexivity
      | rewrite EWBI; clear - WB23 WB15 EWBI; lia
      | unhideW WSZ; destruct WSZ as [X|(_ & X)]; [left; exact X| right; rewrite X; exact WLEN]
      | rewrite EWH, EWS; clear - WHI; lia| rewrite EWN, EWS; clear - WNI; lia
      | clear - DL; lia| clear - DP0; lia| clear - D2 DB3 AH; lia
      | intros _; clear - DP0; lia   (* both: isd_win_tailA's new premise (A_updwinStmt edition 3): end - n = dp <> NULL *)
      | clear - WIM; lia| exact WIM| unhideW WAMu; unfold amem_rng, HIGHMEM_LO, SHB; exact WAMu
      | unhideW WAP; specialize (WAP WNZ); rewrite WLEN in WAP; exact WAP
      | unhideW SWA; exact SWA
      | unhideW DXW; replace (dp + Z.of_nat (length dc) - Z.of_nat (length dc)) with dp by (clear; lia);
        destruct DXW as [X|[X|X]]; [left; exact X| right; right; exact X| right; left; exact X]
      | exact SZ0W2| exact (asan_win_wmonoR _ _ _ _ WAW WM12)| exact WRG| exact WSR
      | unhideW DAP; replace (dp + Z.of_nat (length dc) - Z.of_nat (length dc)) with dp by (clear; lia); exact DAP
      | replace (dp + Z.of_nat (length dc) - Z.of_nat (length dc)) with dp by (clear; lia);
        unhideW CB0; destruct CB0 as (_ & _ & _ & RG' & _); exact RG'
      | intros Cp; replace (dp + Z.of_nat (length dc) - Z.of_nat (length dc)) with dp by (clear; lia);
        destruct (SLD dp (Z.of_nat (length dc)) ltac:(clear; lia) ltac:(clear; unfold zlength; lia) Cp)
          as (SZd & AWd & _ & WSd);
        split; [destruct AWd as (AMd & _); unfold amem_rng, HIGHMEM_LO, SHB in AMd |- *; clear - AMd Cp; lia|];
        split; [unhideW DXS; clear - DXS Cp; lia|];
        split; [eapply shz_keep_allR; [clear - DP0; lia| exact Cp| clear - D2 DB3 AH; lia| exact SZd| exact SHK2]|];
        split; [exact (asan_win_wmonoR _ _ _ _ AWd WM12)| exact WSd]
      | ].
    intros m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' wh' wn' bs' UO MU3 WM3 MI3 RT3 ST3 SZW3 HC3 SZS3
      UC3 WC3.
    cbv beta.
    apply (A_i2wKitA.implMDA_nolog_retA RESV). apply evtF_done.
    pose proof RG as RGx. unhideW RGx. unfold ZiRepA.isk_rangesA in RGx.
    destruct RGx as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & WRA & _).
    destruct (isd_corrA dc s' wh' wn' bs' DL BR ltac:(clear - WB23 WB15 EWBI; lia)
                ltac:(unhideW WSZ; destruct WSZ as [X|(_ & X)]; [left; exact X| right; rewrite X; exact WLEN]) WLEN
                ltac:(rewrite EWH, EWS; clear - WHI; lia) ltac:(rewrite EWN, EWS; clear - WNI; lia)
                ltac:(unhideW WIN; exact WIN) WRA UO) as (A' & EUW & AL' & BL' & AG' & R1 & R2 & R3).
    unhideW SQ'. cbn [fst snd] in SQ'. rewrite EUW in SQ'.
    subst SP. rewrite Z_to_bv_bv_unsigned.
    unfold A_irwStmt.isdw_postA. cbv beta iota.
    split; [apply ITreeAU2.fp_le_refl|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR, fc, m3, [], [].
    split; [reflexivity|]. split; [exact FRM|].
    split; [destruct d; reflexivity|].
    replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
    split; [clear; lia|]. split; [intros b []|]. split; [constructor|]. split; [exact I|].
    set (SPv := bv_unsigned sp) in *.
    assert (MUT : munch [(SPv - 4288, SPv); (shadow_of (SPv - 4288), shadow_of (SPv - 192)); (S + 24, S + 28);
                         (S + 68, S + 96); (W, W + 2 ^ is_wbits s')] m m3).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU12]| eapply munch_weaken; [| exact MU3]];
        intros x Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & H4 & H5 & _).
      - split; [clear - H1; lia| exact I].
      - split; [clear - H1; lia|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5| exact I]. }
    assert (WMT : wmono psegs m m3) by (eapply wmono_trans; [exact WM12| exact WM3]).
    assert (SHX : 2147450880 <= shadow_of (SPv - 4320) /\ shadow_of (SPv - 4288) = shadow_of (SPv - 4320) + 4
                  /\ shadow_of (SPv - 192) = shadow_of (SPv - 4320) + 516 /\ shadow_of (SPv - 4320) + 540 <= 17594333495296
                  /\ Z.of_nat (nshz (SPv - 4320) 4320) = 540 /\ Z.of_nat (nshz (SPv - 4288) 4096) = 512).
    { clear - SP16 LOS LOH G3. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (SZW3' : shz0 psegs m3 (SPv - 4288) 4096).
    { unfold stk_shz0 in SZW3. unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in SZW3.
      replace (SPv - 192 - 4096) with (SPv - 4288) in SZW3 by (clear; lia). exact SZW3. }
    unhideW SAMu. unhideW WAMu.
    assert (SHK : forall P len, 0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2^47 -> (P + len <= lo \/ SPv <= P) ->
              forall x, shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) -> m3 (Mem.wa x) = m (Mem.wa x)).
    { intros Pq len P0 P8 L0 PH PA x Hx.
      pose proof (sh_apartW SPv lo Pq len P0 P8 L0 PA LOS ltac:(clear - LOH; lia)) as SA.
      assert (B : 2147450880 <= shadow_of Pq /\ shadow_of Pq + Z.of_nat (nshz Pq len) <= 17594333495296).
      { clear - P0 L0 PH. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      apply (A_pureA.munch_atP _ m m3 x MUT); [clear - B Hx; lia|]. cbn [outside].
      split; [clear - B Hx LOS LOH; lia|]. split; [clear - SA Hx; lia|].
      split; [clear - B Hx SAMu; lia|]. split; [clear - B Hx SAMu; lia|]. split; [clear - B Hx WAMu; lia| exact I]. }
    (* the heap *)
    split.
    { cbn [app]. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m3 _ HP MUT WMT).
      constructor; [left; left; cbn [fst snd]; clear - LOS LOA G3; lia|].
      constructor; [right; right; left; cbn [fst snd];
                    unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
                    rewrite !Z.shiftr_div_pow2 by lia; clear - SP16 LOS LOA G3; Z.div_mod_to_equations; lia|].
      constructor; [right; left; exists (to_ablock (pS, AS0, nS0));
                    split; [apply in_or_app; left; apply in_map; apply in_or_app; right;
                            exact (LibRepAP.bmapA_In _ _ _ _ LS)| cbn; clear - ES ESZ; lia]|].
      constructor; [right; left; exists (to_ablock (pS, AS0, nS0));
                    split; [apply in_or_app; left; apply in_map; apply in_or_app; right;
                            exact (LibRepAP.bmapA_In _ _ _ _ LS)| cbn; clear - ES ESZ; lia]|].
      constructor; [right; left; exists (to_ablock (pW, AW, nW));
                    split; [apply in_or_app; left; apply in_map; apply in_or_app; right;
                            exact (LibRepAP.bmapA_In _ _ _ _ LW)| cbn; clear - EW1 EW2; lia]|].
      constructor. }
    split; [reflexivity|].
    split.
    { eapply A_i2wKitA.aef_cells_munchA; [exact AEF| exact MUT| exact WMT|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
      destruct SHX as (SX1 & SX2 & SX3 & _).
      repeat split; try exact I; clear - HX SX1 SX2 SX3 LOS LOH SI WIM; lia. }
    split; [exact MI3|]. split; [exact RT3|]. split; [exact ST3|].
    (* the stack's shadow window: kept below and above the memcpy window's, zero after inside it *)
    split.
    { unfold stk_shz0. unfold A_irwStmt.ISDW_STACK_A, A_hookStmt.HOOK_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK.
      replace (80 + 112 + (32 + 4096)) with 4320 by (clear; lia).
      apply shz0_of_zeroW; [clear - LOS LOH; lia| clear; lia| clear - G3; lia|].
      intros x Hx. destruct SHX as (SX1 & SX2 & SX3 & SX4 & SX5 & SX6). rewrite SX5 in Hx.
      assert (OUT : ~ (shadow_of (SPv - 4288) <= x < shadow_of (SPv - 192)) -> m3 (Mem.wa x) = m (Mem.wa x)).
      { intros NS. apply (A_pureA.munch_atP _ m m3 x MUT); [clear - Hx SX1 SX4; lia|]. cbn [outside].
        split; [clear - Hx SX1 SX4 LOS LOH; lia|]. split; [exact NS|].
        split; [clear - Hx SX1 SX4 SAMu; lia|]. split; [clear - Hx SX1 SX4 SAMu; lia|].
        split; [clear - Hx SX1 SX4 WAMu; lia| exact I]. }
      destruct (Z_lt_le_dec x (shadow_of (SPv - 4288))) as [X1|X1].
      - rewrite OUT by (clear - X1; lia).
        apply (A_i2wKitA.shz0_byteA m (SPv - 4320) 4320 x SZ0); [rewrite SX5; clear - Hx; lia| clear - Hx SX1 SX4; lia].
      - destruct (Z_lt_le_dec x (shadow_of (SPv - 192))) as [X2|X2].
        + apply (A_i2wKitA.shz0_byteA m3 (SPv - 4288) 4096 x SZW3'); [rewrite SX6; clear - X1 X2 SX2 SX3; lia
                                                                  | clear - Hx SX1 SX4; lia].
        + rewrite OUT by (clear - X2; lia).
          apply (A_i2wKitA.shz0_byteA m (SPv - 4320) 4320 x SZ0); [rewrite SX5; clear - Hx; lia| clear - Hx SX1 SX4; lia]. }
    (* the client frame *)
    split.
    { intros a Ha HC NX. split; [| intros X; apply WMT, X].
      destruct SHX as (SX1 & SX2 & SX3 & SX4 & SX5 & SX6).
      assert (OUT : ~ (shadow_of (SPv - 4288) <= a < shadow_of (SPv - 192)) -> m3 (Mem.wa a) = m (Mem.wa a)).
      { intros NS. apply (A_pureA.munch_atP _ m m3 a MUT Ha). cbn [outside].
        destruct (A_i2wKitA.aclient_splitA AI _ _ _ _ _ _ _ HP HC) as [CA|CA].
        - split; [clear - CA; lia|].
          split; [exact NS|].
          split; [intros Hin; apply NX; unfold A_irwStmt.isdX; right; left; exists (is_self_blk ist), (pS, AS0, nS0);
                  split; [left; reflexivity|]; split; [exact LS'|]; unfold ab3_addr, ab3_size; cbn [fst snd];
                  clear - Hin ES ESZ; lia|].
          split; [intros Hin; apply NX; unfold A_irwStmt.isdX; right; left; exists (is_self_blk ist), (pS, AS0, nS0);
                  split; [left; reflexivity|]; split; [exact LS'|]; unfold ab3_addr, ab3_size; cbn [fst snd];
                  clear - Hin ES ESZ; lia|].
          split; [intros Hin; apply NX; unfold A_irwStmt.isdX; right; left; exists wb, (pW, AW, nW);
                  split; [unfold LibRepA.inf_blksA; rewrite WBI; right; left; reflexivity|]; split; [exact LW|];
                  unfold ab3_addr, ab3_size; cbn [fst snd]; clear - Hin EW1 EW2; lia| exact I].
        - split; [clear - CA LOA LOS; lia|].
          split; [exact NS|].
          split; [intros Hin; apply NX; unfold A_irwStmt.isdX; right; left; exists (is_self_blk ist), (pS, AS0, nS0);
                  split; [left; reflexivity|]; split; [exact LS'|]; unfold ab3_addr, ab3_size; cbn [fst snd];
                  clear - Hin ES ESZ; lia|].
          split; [intros Hin; apply NX; unfold A_irwStmt.isdX; right; left; exists (is_self_blk ist), (pS, AS0, nS0);
                  split; [left; reflexivity|]; split; [exact LS'|]; unfold ab3_addr, ab3_size; cbn [fst snd];
                  clear - Hin ES ESZ; lia|].
          split; [intros Hin; apply NX; unfold A_irwStmt.isdX; right; left; exists wb, (pW, AW, nW);
                  split; [unfold LibRepA.inf_blksA; rewrite WBI; right; left; reflexivity|]; split; [exact LW|];
                  unfold ab3_addr, ab3_size; cbn [fst snd]; clear - Hin EW1 EW2; lia| exact I]. }
      destruct (Z_lt_le_dec a (shadow_of (SPv - 4288))) as [X1|X1]; [apply OUT; clear - X1; lia|].
      destruct (Z_lt_le_dec a (shadow_of (SPv - 192))) as [X2|X2]; [| apply OUT; clear - X2; lia].
      rewrite (A_i2wKitA.shz0_byteA m3 (SPv - 4288) 4096 a SZW3')
        by first [rewrite SX6; clear - X1 X2 SX2 SX3; lia| clear - X1 X2 SX1 SX2 SX3 SX4; lia].
      rewrite (A_i2wKitA.shz0_byteA m (SPv - 4320) 4320 a SZ0)
        by first [rewrite SX5; clear - X1 X2 SX2 SX3; lia| clear - X1 X2 SX1 SX2 SX3 SX4; lia].
      reflexivity. }
    split; [cbv [zr_rc zret0 Z_OK]; clear; lia|].
    split.
    { cbn [map app].
      assert (EBL : LibRepA.inf_blksA (iset_havedict (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictKit.uwk_res (arr_of_list dc) (zlength dc) (zlength dc) ist) 1)
                    = LibRepA.inf_blksA ist).
      { pose proof (ZiRepLawsA.SEQ_ids _ _ SQ') as (E1 & E2 & _).
        unfold LibRepA.inf_blksA.
        cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_havedict iset_window iset_whave iset_wnext iset_wsize] in E1, E2 |- *.
        rewrite <- E1, <- E2. rewrite ESB', EWB'. reflexivity. }
      rewrite EBL. apply Permutation_refl. }
    split.
    { cbn [zr_strm zret0 zc_strm app]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
      exists (iset_havedict (iset_window (iset_whave (iset_wnext (iset_wsize s' (2 ^ is_wbits s')) wn') wh') A') 1).
      pose proof (ZiKeepRq.isetdict_rqp _ _ _ _ _ _ _ _ _
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi.ZiSetdictU.isd_run_win req_fa G0 ist (mkZCall [] 0 z) dc
                       (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) wb P WBI)) as RQM.
      split; [split; [exact SQ'| transitivity (ZiSeqR.rqp ist); [exact (ZiSeqR.seqr_rqp _ _ SQR)| symmetry; exact RQM]]|].
      exists S, W, h.
      unhideW SAt. unhideW SHs. destruct SHs as (SZP0 & _ & SZWW). pose proof (SZWW WNZ) as SZWw. rewrite WLEN in SZWw.
      assert (PV8 : pv mod 8 = 0) by (clear - G6; exact G6).
      apply (isd_rep_winA m m3 _ HA pv z s' S W h wh' wn' A' SAt WNZ).
      - intros x Hx. apply (A_pureA.munch_atP _ m m3 x MUT); [clear - Hx PVR; lia|]. cbn [outside].
        unhideW PST. unhideW PSA. unhideW PWA. unhideW PAMu.
        split; [clear - Hx PST; lia|].
        split; [destruct SHX as (SX1 & SX2 & SX3 & SX4 & _); clear - Hx PAMu SX1 SX2 SX3 SX4; lia|].
        split; [clear - Hx PSA; lia|]. split; [clear - Hx PSA; lia|]. split; [clear - Hx PWA; lia| exact I].
      - intros x Hx HO. apply (A_pureA.munch_atP _ m m3 x MUT); [clear - Hx SR47; lia|].
        cbn [outside] in HO |- *. destruct HO as (O1 & O2 & _).
        unhideW SST. unhideW SWA.
        split; [clear - Hx SST; lia|].
        split; [destruct SHX as (SX1 & SX2 & SX3 & SX4 & _); clear - Hx SAMu SX1 SX2 SX3 SX4; lia|].
        split; [exact O1|]. split; [exact O2|]. split; [clear - Hx SWA; lia| exact I].
      - exact WMT.
      - unfold shz0, u8ro in *. eapply ZiRepLawsA.bytes_keepK; [exact SZP0|]. intros x Hx. rewrite repeat_length in Hx.
        apply (SHK pv 112); [clear - PVR; lia| exact PV8| clear; lia| clear - PVR; lia| unhideW G8; exact G8
                            | exact Hx].
      - exact SZS3.
      - rewrite AL'. destruct SZWw as (r & Hr & Hb). exists r. split; [exact Hr|]. unfold u8ro in *.
        eapply ZiRepLawsA.bytes_keepK; [exact Hb|]. intros x Hx.
        assert (LEN : length (shz_bytes W (2 ^ is_wbits s') r) = nshz W (2 ^ is_wbits s')).
        { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
          pose proof (nshz_pos W (2 ^ is_wbits s') ltac:(clear - WR47; lia) ltac:(clear - P2; lia)) as NSP.
          clear - NSP. lia. }   (*                the lia over NSP alone (was 19.9 s u over the whole context) *)
        rewrite LEN in Hx.
        apply (SHK W (2 ^ is_wbits s')); [clear - WR47; lia| clear - W16; Z.div_mod_to_equations; lia| clear - P2; lia
                                         | clear - WR47; lia
                                         | unhideW WAP; specialize (WAP WNZ); rewrite WLEN in WAP; exact WAP| exact Hx].
      - exact (isd_cells_hdA m3 S pv _ _ _ _ _ _ _ _ _ HC3 ltac:(clear; lia)).
      - exact UC3.
      - intros i Hi. rewrite AL' in Hi. rewrite AG' by exact Hi.
        pose proof (win_cells_of_rwA m3 W _ bs' WC3) as WCC. rewrite Z2Nat.id in WCC by (clear - P2; lia).
        exact (WCC i Hi).
      - rewrite AL', WLEN. reflexivity.
      - exact R1.
      - exact R2.
      - exact R3.
      - intros i Hi. rewrite AL' in Hi. rewrite AG' by exact Hi.
        pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) bs' (Z_to_bv 8 0))) as BU. unfold bv_modulus in BU.
        change (2 ^ Z.of_N 8) with 256 in BU. clear - BU. lia. }
    split; [intros _; unhideW CAR'; exact CAR'|].
    pose proof (ZiRepLawsA.SEQ_ids _ _ SQ') as (_ & _ & E3).
    cbn [is_head iset_havedict iset_window iset_whave iset_wnext iset_wsize] in E3 |- *. rewrite <- E3. exact EHD'.
  Qed.
End IsdW.

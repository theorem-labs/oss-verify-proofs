(*                      (row A_A20;    ): the r2 statement, from           's e11 base of         D17b/DUA/Sp/A20_rihT.v,
   carried to the r2 walk D17b/DUA/Tr2/Sp/A_tr_20A (        ): V in s10 (11-15: s11); the shadow base SHB in s6, the
   register the r2 checks use (11-15: [S1 + 512] read into t1); &ihdr from the frame slot 376 (11-15: held in s3); the end is
   keep's set-up A_tr_20A.A20_KEEP = target_run+0x3620 (11-15: A20_RET_R4). s3 and s11 are untouched by r2's report_ihdr.
   Everything else as the 11-15 text. *)
(*                   (            's lane, arm 20 on the NO-PATCH ASan image): THE STATEMENT OF ARM 20's INLINED
   report_ihdr (      's A_tr_20A a20A_s8 .. a20A_s11: from note_msg's return A20_RET_NM to keep's set-up A20_RET_R4),
   in continuation form, OPENED as        's patched site statement A_rihdrS.report_ihdr_siteAo_stmt (MemInvAo at the
   caller's LA / LBL / errv in, the same witnesses out), so the tail (A20_topTA) takes it as ONE Section hypothesis
   and A20_rihA proves it. The model is ZArmsGen.report_ihdr "hdr" (what it prints: A20_rihS.rih_linesA).
   What the continuation gets, beyond the site's post: every byte at and above target_run's frame base S1 kept (the
   note runs from S1 - 16, the reports from S1), and every cell and byte inside a live heap block of the caller kept
   (the notes' munch keeps a live heap block: A_noteKeepA).
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_20A A20_rihS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
Local Notation wz z := (Z_to_bv 64 z).

Section RihT.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** arm 20's inlined report_ihdr, from note_msg's return to A20_RET_R4, then [k] *)
  Definition rih20o_stmt : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) (errv : word)
           {B} (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B)
           (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop)
           (y1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3 ->
      ac_sp F = ac_s1 F + A_TRF_SIZE ->
      rw_cells psegs m (ac_s1 F + 376) [C8 (wz A_tr_20A.A_IHDR)] ->
      A20_rihS.rih_cellsA m RNG LA (ac_lo F) (ac_s1 F) (d_t d) ->
      d_out_bytes d + 4 * 239 < 2^63 -> frm0 fc ->
      (forall (s' : PStateA) (RNG' : footprint) (m' : mem) (FR' : bvmap 5 word) (fc' : bv 32)
              (y1' x5' x6' x7' x10' x11' x12' x13' x14' x15' x16' x17' x28' x29' x30' x31' : word),
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' -> frm0 fc' ->
         MemInvAo librep hp AI glob_shzA F RNG' (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d)) d) s' m'
           (A20_rihS.vnotes_vmcA (A20_rihS.rih_linesA (d_t d)) c) LA LBL errv ->
         presFA AI F (winVA F) m m' ->
         (forall a, ac_s1 F <= a < 2^64 -> m' (Mem.wa a) = m (Mem.wa a)) ->
         (forall b A cs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
            A + Z.of_nat (cells_size cs) <= ab3_addr b + ab3_size b ->
            rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
         (forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
            A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b ->
            bytes_at psegs m A bs -> bytes_at psegs m' A bs) ->
         implMDA RNG' (k tt (A20_rihS.vnotes_dA (A20_rihS.rih_linesA (d_t d)) d)) s' Q
           (MS (mkR y1' (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5' x6' x7' x8 (wz (ac_s1 F))
                    x10' x11' x12' x13' x14' x15' x16' x17'
                    x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28' x29' x30' x31')
               FR' (wz A_tr_20A.A20_KEEP) fc' None m' (seg_rom psegs))) ->
      implMDA RNG (bindD (ZArmsGen.report_ihdr (ptr:=aptrA) psa_so set_so_psa (DslBytes.s "hdr"%string)) k d) s Q
        (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
            FR (ret_pc (wz A_tr_20A.A20_RET_NM)) fc None m (seg_rom psegs)).
End RihT.

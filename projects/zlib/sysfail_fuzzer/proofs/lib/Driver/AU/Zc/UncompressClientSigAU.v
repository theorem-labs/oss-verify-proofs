(* Machine-generated data computed from the task's compiled program image. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA DeflPremA TreesApiF6a FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ImgShKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcStmtSAE.
Definition A_UNCOMPRESS2 : Z := AddrAUS.f_uncompress2.
Definition A_UNCOMPRESS : Z := AddrAUS.f_uncompress.
Definition UNZ_MALLOCS : list Z := [AddrAUS.f_inflateInit_ + 0x138].
Definition ZC_VER_U : Z := AddrAUS.d_uncompr____str.
Definition UNZ_FREE_RAS : list Z := [AddrAUS.f_inflateEnd + 0x138; AddrAUS.f_inflateEnd + 0x168].
Section ZcStmtSAE.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Variable INF_IMG : mem -> Prop.

  Definition zc_postuA_e (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem) (errv : word) (den : bool) (lo dst dcap dlc slc : Z)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk L RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc'
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS_A
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegsAUS m' /\ RtCellsA.rt_cellsA m' /\ rw_cells psegsAUS m' RERRNO_A [C4 (if den then Z_to_bv 64 12 else errv)]
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.CompressClientShadowAU.keep m m'
      /\ stk psegsAUS m' lo (bv_unsigned sp)
      /\ stk_shz0 psegsAUS m' (bv_unsigned sp) ZC_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ zcXA dst dcap dlc slc a ->
            m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegsAUS m' dst [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegsAUS m' dlc [C8 (wz dlen')]
      /\ (slc <> 0 -> rw_cells psegsAUS m' slc [C8 (wz slen')])
      /\ -2^31 <= rcv < 2^31 /\ (rcv = 0 -> dlen' = zlength out) /\ 0 <= dlen' <= dcap /\ 0 <= slen' < 2^64.

  Definition uncompress2_stmtSAE : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      zc_preA_e AI RESV L RNG d s LB LBL FK m errv ra sp tp fc lo UNZ_MALLOCS UNZ_FREE_RAS ZC_VER_U -> INF_IMG m ->
      bytes_at psegsAUS m src (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      0 < src -> bytes_at psegsAUS m (src - 4) (Stdio.to_bytes [0; 0; 0; 0]) ->
      rw_cells psegsAUS m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegsAUS m dlc [C8 (wz dlen)] -> dlc mod 8 = 0 ->
      rw_cells psegsAUS m slc [C8 (wz (zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      zc_clientA AI LB FK (bv_unsigned sp) (src - 4) (zlength inb + 4) -> zc_clientA AI LB FK (bv_unsigned sp) dst dlen ->
      zc_clientA AI LB FK (bv_unsigned sp) dlc 8 -> zc_clientA AI LB FK (bv_unsigned sp) slc 8 ->

      in_blocksSAE LB (src - 4) (zlength inb + 4) ->
      (in_blocksSAE LB dst dlen
       \/ in_fake_listSAE FK dst dlen) ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src - 4 \/ src + zlength inb <= slc) ->
      (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      AddrAUS.img_hi <= src - 4 -> AddrAUS.img_hi <= dst -> AddrAUS.img_hi <= dlc -> AddrAUS.img_hi <= slc ->
      src + zlength inb <= 2^47 -> dst + dlen <= 2^47 -> dlc + 8 <= 2^47 -> slc + 8 <= 2^47 ->
      slice_okSAE RNG m (src - 4) (zlength inb + 4) -> slice_okSAE RNG m dst (Z.max 1 dlen) ->
      slice_okSAE RNG m dlc 8 -> slice_okSAE RNG m slc 8 ->

      in_fake_listSAE FK dlc 8 ->

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->

      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; AddrAUS.f_updatewindow + 0xf4] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0
           (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
           zc_postuA_e ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m errv
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d)) lo dst dlen dlc slc
             rcv out dlen' slen' d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_UNCOMPRESS2) fc None m (seg_rom psegsAUS)).

  Definition uncompress_stmtSAE : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      zc_preA_e AI RESV L RNG d s LB LBL FK m errv ra sp tp fc lo UNZ_MALLOCS UNZ_FREE_RAS ZC_VER_U -> INF_IMG m ->
      bytes_at psegsAUS m src (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      0 < src -> bytes_at psegsAUS m (src - 4) (Stdio.to_bytes [0; 0; 0; 0]) ->
      rw_cells psegsAUS m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegsAUS m dlc [C8 (wz dlen)] -> dlc mod 8 = 0 ->
      zc_clientA AI LB FK (bv_unsigned sp) (src - 4) (zlength inb + 4) -> zc_clientA AI LB FK (bv_unsigned sp) dst dlen ->
      zc_clientA AI LB FK (bv_unsigned sp) dlc 8 ->
      in_blocksSAE LB (src - 4) (zlength inb + 4) ->
      (in_blocksSAE LB dst dlen
       \/ in_fake_listSAE FK dst dlen) ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      AddrAUS.img_hi <= src - 4 -> AddrAUS.img_hi <= dst -> AddrAUS.img_hi <= dlc ->
      src + zlength inb <= 2^47 -> dst + dlen <= 2^47 -> dlc + 8 <= 2^47 ->
      slice_okSAE RNG m (src - 4) (zlength inb + 4) -> slice_okSAE RNG m dst (Z.max 1 dlen) ->
      slice_okSAE RNG m dlc 8 ->

      in_fake_listSAE FK dlc 8 ->

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->

      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; AddrAUS.f_updatewindow + 0xf4] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0
           (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
           zc_postuA_e ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m errv
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d)) lo dst dlen dlc 0
             rcv out dlen' slen' d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_UNCOMPRESS) fc None m (seg_rom psegsAUS)).

End ZcStmtSAE.

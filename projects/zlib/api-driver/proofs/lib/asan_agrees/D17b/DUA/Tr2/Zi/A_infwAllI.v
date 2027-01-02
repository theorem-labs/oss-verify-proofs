(*            (shared C5               , rules               ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 e97105dda612672d11aab415c7c99e8a *)
(* g-residue (inflate() on ASan, the A_infwAll census,          ,           ): A_infwAll.inflate_all_okA at the ASan
   allocator's instance AI := AInstanceF.AI_of AInstanceF.AHI_free, with every Section hypothesis discharged by a laid
   theorem except the two J6A loops, which wait on the arms:
   - HSM0: mmap-port's SmOcc6a.stack_malloc_occ6a_0 (AHEAP (AI_of _) = AHEAP_P AHI, AInstanceF.AI_of_E);
   - ADLER:        's Ck6aNcF.adler32_run6aF_nc_ok (any adler value); CRC: Ck6aProofF.crc32_run6aF_ok;
   - MC: AsanCalleeR6a.asan_memcpy_run6aR_ok; UWW / UWF: pc-inflate's A_updwinF.auwA_enterW_ok /
     A_uwFromWinF.auwA_from_win_ok;
   - DISPATCH / ENTRYC / PADC: the model's InfcLoop.dispatch_okc, InfcCall.entryc, InflatePad.inf_loop_pad;
   - MSGV: A_infwMsgA.msgv_okA;
   - FREL: FrameRelA.fake_release_AHI; FFA / FSH / FBLK / FHB: FrameFlagA.fake_flag_AI_of, FrameShA.frame_sh_AI_of /
     frame_blk_AI_of / frame_hb_AI_of;
   - ACI_INF: aci_infI below (the R segment holds inflate's order and fixed tables);
   - LOOPT / LOOPHT: Section hypotheses here, discharged by InflLoopT6a.inf_loop_simAT / InflHdLoopAT.hloop_simAT
     once every mode has its arm.
   rH (          (c)): the loops are LOOPTH / LOOPHTH at G4's heap fact HPI, discharged by A_infwDispI's
   inf_loop_simATH_I / hloop_simATH_I (every mode's arm, CHECK included); FGEO by FrameShA.frame_geo_AI_of. No Section
   hypotheses remain. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmOcc6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShAI AsanLawsAI.   (*               r2: the instance theorems' r2 homes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aProofF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aNcF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InfcLoop InfcCall InflatePad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwFromWinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwAll. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi Require A_infwMsgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwDispI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (*               RETARGET (aci_infI below) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import ListNotations.
#[local] Set Keyed Unification.   (*               r2:     ;        's AsanW/AInstanceF set it Global (l.21), its r2 edition is local *)
Open Scope Z_scope.

(** ACI_INF at the instance: the R segment [AddrA.img_lo, AddrA.seg1_lo + 0x1000) is a client range and holds inflate's
    order table (InflCtx6a.IA_ORDER) and fixed tables (they end at InflCtx6a.IA_DISTFIX + 128) *)
Lemma aci_infI : forall {rc : runConstT} FREE,
  exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of FREE))
             /\ fst iv <= InflCtx6a.IA_ORDER /\ InflCtx6a.IA_DISTFIX + 128 <= snd iv.
Proof.
  (* RETARGET (             , retarget_r5 REVIEW, proof only): the witness is r2's first drv_img_ranges row (AsanW/ADslRanges:
     the R segment page-rounded with the first text page), written as that row is; the 11-15 text had the same row as two
     literals *)
  intros rc FREE. exists (AddrA.img_lo, addr! (AddrA.seg1_lo + 0x1000)). split.
  - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI. left. reflexivity.
  - unfold InflCtx6a.IA_ORDER, InflCtx6a.IA_DISTFIX. cbn [fst snd]. lia.
Qed.

Section AllI.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

  Theorem inflate_all_okI :
    A_infwStmt.inflate_stmtA (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AHI_free) RESV.
  Proof.
    apply A_infwAll.inflate_all_okA.
    all: first [ exact SmOcc6a.stack_malloc_occ6a_0
               | exact (fun fx => @A_infwDispI.inf_loop_simATH_I fx _)
               | exact (fun fx => @A_infwDispI.hloop_simATH_I fx _)
               | exact (fun fx => @Ck6aNcF.adler32_run6aF_nc_ok fx)
               | exact (fun fx => @Ck6aProofF.crc32_run6aF_ok fx)
               | exact AsanCalleeR6a.asan_memcpy_run6aR_ok
               | exact A_updwinF.auwA_enterW_ok | exact A_uwFromWinF.auwA_from_win_ok
               | exact InfcLoop.dispatch_okc | exact InfcCall.entryc | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U.InflCallC.padc_proof
               | exact A_infwMsgA.msgv_okA
               | exact FrameRelA.fake_release_AHI
               (* r2 (             ): r2's FrameFlagA / FrameShA keep only the laws; the instance theorems moved to
                  AsanLawsAI (fake_flag) and FrameShAI (sh / blk / hb / geo), same statements *)
               | exact (AsanLawsAI.fake_flag_AI_of _) | exact (FrameShAI.frame_sh_AI_of _)
               | exact (FrameShAI.frame_blk_AI_of _) | exact (FrameShAI.frame_hb_AI_of _)
               | exact (FrameShAI.frame_geo_AI_of _)
               | exact (aci_infI _) ].
  Qed.
End AllI.

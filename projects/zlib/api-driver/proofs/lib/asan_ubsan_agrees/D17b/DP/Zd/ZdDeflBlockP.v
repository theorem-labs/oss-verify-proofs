(*              (Part D, ZD2_P's params field,           ): ZdParamsP's ZD_BLOCK (the inner deflate(strm, Z_BLOCK) of
   deflateParams at next_in = NULL) at the concrete srep_def / trep, from E7g's ZdDeflCallGP.deflate_call_okg at inp = 0,
   inb = []: the P twin of                                 The same two named premises as ZdDeflTopP's deflate_stmtP_of,
   word for word (DRG in the deflate_run6pge form, DFACTS with the twin the run uses), here taken at inb = [] and
   flush = Z_BLOCK, so one discharge of DFACTS closes both deflate and deflateParams' inner flush. The result's
   avail_in = 0 comes from the twin's zpost_ok and DEQs' stream equality. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6xApip CalleeKits6p DeflEarly6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP. (*     ,             (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdTwinU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflCallGP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflTopP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdRdiDeflStmtU.   (* r17 *)
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

#[local] Abbreviation mem := (word -> option byte).

Lemma gm_fst_b : forall gzh s zc f, fst (deflate_gm gzh s zc f) = fst (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) f).
Proof. intros gzh s zc f. unfold deflate_gm. cbv zeta. destruct (deflate_core_g gzh _ f); reflexivity. Qed.

Section DeflBlk.
Context {rc : runConstT}.
Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
Hypothesis DRG : forall fx : OP.FPState, @DeflEarly6p.deflate_run6pge fx CalleeKits6p.ROM6p SAFEG.
Hypothesis DFACTS : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  ZdRepP.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh -> trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l ->
           Z.land (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) 65535 <= zlength l)) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepP.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts SAFEG (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z) flush.

(** ZdParamsP's ZD_BLOCK, verbatim, at trep := ZtRepP.trep *)
(** r17: deflate() keeps the RDI text (ZdRdiDeflStmtU.RDI_DEFLATE,             's item (b)) *)
Hypothesis RDI_DEFL : ZdRdiDeflStmtU.RDI_DEFLATE.
(** r17d: the header table's extra fields are bytes (trep; ZdDeflUnionU.byx_stmtU word for word) *)
Hypothesis BYXT : forall (m : word -> option byte) (t : DslZlib.zt) (LA : list block) HA g, trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) g) with Some l => l | None => [] end).

Theorem zd_block_ofP : forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt) (m : mem)
         (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      ZdRepP.srep_def m L HA pv z ds -> trep m t LA HA ->
      mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + (ZdStmtDP.ZD_STACK_P - 48) <= bv_unsigned sp ->
      bv_unsigned sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      ZdStmt2DP.stk_apart L pv ds lo sp ->
      ArmStmtP.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
      ZdStmt2DP.zs_cursors m pv 0 0 outp out_cap ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds 0 out_cap Z_BLOCK = false ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
      bv_unsigned sp <= 2^63 -> pv + ZdStmtDP.ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, GzHeader.gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
         /\ (forall l, GzHeader.gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> Z.land (GzHeader.gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) 65535 <= ZIface.zlength l)) ->
      (forall m' : mem, munch (ZdStmt2DP.strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)])
                              m m' -> trep m' t LA HA) ->
      evt psegs
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds
                                        (mkZCall [] out_cap z) Z_BLOCK in
           ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
             (ZdStmt2DP.strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m (zr_rc zr)
             (fun m' => ZdRepP.srep_def m' L HA pv (zr_strm zr) ds'
                        /\ ZdStmt2DP.zs_cursors m' pv 0 0 (outp + Prelim.zlength (zr_output zr)) (out_cap - Prelim.zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                                                 CB (Z.to_nat (out_cap - Prelim.zlength (zr_output zr))) junk'])
                        /\ Prelim.zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ cs_avail_in (ds_strm ds') = 0
                        /\ DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 Z_BLOCK) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZdStmt2DP.P_DEFLATE) fc None m (seg_rom psegs)).
Proof.
  intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         lo pv outp out_cap z ds junk
         SR TR MI ST STK SPA RA2 FRM SAP UR ATL PVI CUR OUT OC OIMG O0 OSP GB OAP SP63 PV63 OUT63 HD HNUL HF.
  pose proof ATOP_lo as AL.
  assert (ZL0 : zlength (@nil Z) = 0) by reflexivity.
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
  pose proof SR as SRr. destruct SRr as (_ & _ & _ & RR1 & RR2 & RR3 & RRD).   (* r17 *)
  pose proof SA0 as SAz. destruct SAz as (ZSz & _).   (* r17d: the stream's counters *)
  destruct ZSz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _).
  pose proof (RDI_DEFL _ ds z [] out_cap Z_BLOCK (conj RR1 (conj RR2 RR3)) RRD ZTI ZTO ZDT (Forall_nil _) ltac:(reflexivity) OC
              ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia) GB HD HNUL
              (fun _ => BYXT m t LA HA (ds_gzhead ds) TR)) as RDQ.
  destruct (DFACTS m L HA LA t pv z ds ds0 S p gh [] out_cap Z_BLOCK SR DQ0 SA0 TR (Forall_nil _) ltac:(lia) OC
              ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia) GB HD HNUL)
    as (ds' & DQ & SA & HS & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY & HD').
  pose proof (ZdTwinU.DEQs_def_blks ds ds' DQ) as EB.
  pose proof SA as SA1.
  destruct SA1 as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & BO) & _).
  assert (PV0 : 0 < pv) by (destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & _); exact P0).
  (* the NULL input: no bytes, its byte below (-1) off the stream and the blocks *)
  assert (BI : bytes_at psegs m 0 (Stdio.to_bytes [])).
  { change (Stdio.to_bytes []) with (@nil byte). split; [lia|]. split; [cbn [length Z.of_nat]; lia|].
    intros i Hi. cbn [length] in Hi. lia. }
  assert (IAP : forall a, 0 - 1 <= a < 0 + zlength (@nil Z) ->
                  ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a).
  { intros a Ha. split.
    - unfold LibRepP.fp_strm. lia.
    - intros (b & blk & Hin & HL & Hr). rewrite <- EB in Hin. destruct (BO b blk Hin HL) as (B0 & _). lia. }
  assert (OAP' : forall a, outp - 1 <= a < outp + out_cap ->
                   ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a
                   /\ ~ (0 - 1 <= a < 0 + zlength (@nil Z))).
  { intros a Ha. destruct (OAP a Ha) as (H1 & H2). split; [exact H1|]. split; [exact H2|]. lia. }
  (* the model's result has the twin's stream (DEQs' core fields), whose avail_in is 0 (the twin's zpost_ok) *)
  assert (AV : cs_avail_in (ds_strm (fst (deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds
                                            (mkZCall [] out_cap z) Z_BLOCK))) = 0).
  { pose proof (ZdTwinU.DEQs_f _ _ EQD) as F2. do 44 (destruct F2 as (_ & F2)). rewrite <- F2.
    rewrite gm_fst_b. destruct ZP as ((NI0 & AI0 & EIN) & _). cbn [zc_input] in EIN. lia. }
  eapply evt_mono.
  { exact (ZdDeflCallGP.deflate_call_okg SAFEG CalleeKits6p.ROM6p ZdDeflTopP.rom6xp_of_clear DRG L HA LA t
             (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) m F fc
             ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             lo pv Z_BLOCK 0 outp out_cap [] z ds junk ds' S p gh
             DQ SA MI ST ltac:(unfold ZdStmtDP.ZD_STACK_P in STK; lia) RA2 FRM SAP UR ATL PVI CUR BI OUT ltac:(lia)
             OIMG O0 OSP (Z.le_refl 0) (or_intror eq_refl) ltac:(right; lia) IAP OAP' SP63 PV63 ltac:(lia) OUT63
             eq_refl TR HF HNUL HS EQR EQD ZP RG BW BP BS IV R4 LG SY RDQ). }
  intros ms' H. revert H AV HD'.
  destruct (deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (mkZCall [] out_cap z) Z_BLOCK)
    as [ds1 zr]. cbv beta iota. cbn [fst].
  unfold ZdStmt2DP.zd_ret.
  intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m'
          & EMS & FRM' & RCR & MU & WM & MI' & ST' & SD & CUR' & OUT' & CONS & NOUT & BYT) AV HD'.
  assert (C0' : zr_consumed zr = 0) by lia.
  rewrite C0', ZL0 in CUR'. rewrite Z.add_0_r, Z.sub_0_r in CUR'.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
  split; [exact EMS|]. split; [exact FRM'|]. split; [exact RCR|]. split; [exact MU|]. split; [exact WM|].
  split; [exact MI'|]. split; [exact ST'|].
  split; [exact SD|]. split; [exact CUR'|]. split; [exact OUT'|]. split; [exact NOUT|]. split; [exact BYT|].
  split; [exact AV| exact HD'].
Qed.

End DeflBlk.

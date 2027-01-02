(*              (Part D, C1,           ): C1, deflate_stmtU at ZcRep0U.srep_def_zc0 (the zc hooks and a Z_NULL gzhead,
               's              ) and the trivial trep, compress2's DEF: the zc twin of ZdDeflTopU.deflate_stmtU_of at
   gzhead 0. The run is DRG (any SAFEG the deflate_run6uge form covers), the lift is ZdDeflCallG0ZcU.deflate_call_ok0zc,
   the per-call model facts are DFACTS0 at zc, and deflate keeps gzhead (ZtKeepD), so the result is at gzhead 0 too.
   Section premises: DRG and DFACTS0. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require CalleeKits6u DeflEarly6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflCallG0ZcU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcRep0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdRdiDeflStmtU.   (* r17 *)
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

#[local] Abbreviation mem := (word -> option byte).

(** deflate keeps gzhead *)
Lemma gzhead_deflate_gm : forall gzh ds zc flush, ds_gzhead (fst (deflate_gm gzh ds zc flush)) = ds_gzhead ds.
Proof.
  intros gzh ds zc flush.
  pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) flush) as GK. unfold ZtKeepD.gzk in GK.
  unfold deflate_gm. cbv zeta.
  destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call zc)) flush) as [X r]. cbn [fst] in *.
  rewrite GK. destruct ds; reflexivity.
Qed.

Section DeflTop0Zc.
Context {rc : runConstT}.
Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
Hypothesis DRG : forall fx : OP.FPState, @DeflEarly6u.deflate_run6uge fx CalleeKits6u.ROM6u SAFEG.

(** DFACTS0: ZdDeflTopU's DFACTS at zc and a Z_NULL gzhead (no trep: the trivial one says nothing) *)
Hypothesis DFACTS0 : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) (t : DslZlib.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  ZdRepU.srep_def_hz AddrU.f_zcalloc AddrU.f_zcfree 0 m L HA pv z ds -> ZdDeqU.DEQs ds ds' ->
  ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0 m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds -> ds_gzhead ds = 0 ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds''
    /\ ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0 m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts SAFEG (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z)
         flush.

(** r17: deflate() keeps the RDI text (ZdRdiDeflStmtU.RDI_DEFLATE,             's item (b)) *)
Hypothesis RDI_DEFL : ZdRdiDeflStmtU.RDI_DEFLATE.

Theorem deflate_stmtU_of0zc : ZdStmt2DU.deflate_stmtU ZcRep0U.srep_def_zc0 (fun _ _ _ _ => True).
Proof.
  unfold ZdStmt2DU.deflate_stmtU.
  intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         lo pv flush inp outp out_cap inb z ds junk
         SR TR PRE SAP UR ATL PVI CUR BI BYR IL OUT OC OIMG O0 OSP FL GB I0 ISP IAP OAP SP63 PV63 IN63 OUT63 HD HNUL HF.
  destruct SR as (SR & G0).
  change (ZdRepU.srep_def_h HK_ZC m L HA pv z ds) with (ZdRepU.srep_def_hz AddrU.f_zcalloc AddrU.f_zcfree 0 m L HA pv z ds)
    in SR.
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
  destruct PRE as (MI & ST & STK & _ & RA2 & FRM).
  pose proof SR as SRr. destruct SRr as (_ & _ & _ & RR1 & RR2 & RR3 & RRD).   (* r17 *)
  pose proof SA0 as SAz. destruct SAz as (ZSz & _).   (* r17d: the stream's counters *)
  destruct ZSz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _).
  pose proof (RDI_DEFL _ ds z inb out_cap flush (conj RR1 (conj RR2 RR3)) RRD ZTI ZTO ZDT BYR IL OC FL GB HD
                (fun NZ => False_ind _ (NZ G0)) (fun NZ => False_ind _ (NZ G0))) as RDQ.
  destruct (DFACTS0 m L HA t pv z ds ds0 S p gh inb out_cap flush SR DQ0 SA0 BYR IL OC FL GB HD G0)
    as (ds' & DQ & SA & HS & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY & HD').
  pose proof (ZdDeflCallG0ZcU.deflate_call_ok0zc SAFEG CalleeKits6u.ROM6u ZdDeflTopU.rom6x_of_clear DRG L HA
                (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) m F fc
                ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo pv flush inp outp out_cap inb z ds junk ds' S p gh
                DQ SA MI ST ltac:(unfold ZdStmtDU.ZD_STACK_U in STK; lia) RA2 FRM SAP UR ATL PVI CUR BI OUT ltac:(lia)
                OIMG O0 OSP ltac:(lia) (or_introl I0) ISP IAP OAP SP63 PV63 IN63 OUT63 G0
                HS EQR EQD ZP RG BW BP BS IV R4 LG SY RDQ) as RUN.
  eapply evt_mono; [exact RUN|].
  assert (G1 : ds_gzhead (fst (deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds
                                          (mkZCall inb out_cap z) flush)) = 0)
    by (rewrite gzhead_deflate_gm; exact G0).
  revert HD' G1. destruct (deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (mkZCall inb out_cap z) flush)
    as [ds1 zr]. cbn [fst]. intros HD' G1 ms'.
  apply ZdDeflTopU.zd_ret_mono. intros m' (A & B & C & D & E & G).
  exact (conj (conj A G1) (conj B (conj C (conj D (conj E (conj G HD')))))).
Qed.

End DeflTop0Zc.

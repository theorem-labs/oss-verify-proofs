(*              (Part D, the deflate top, step 2 W,           ): deflate_stmtU at the concrete srep_def / trep, from
   E7g's ZdDeflCallGU.deflate_call_okg (any gzhead). Two Section premises, both named:
   - DRG: the deflate run instance at ROM6u (       's D6U/DeflInst6x.deflate_run6ug_U6,             its ROM is
     CalleeKits6u.ROM6u, the read-only window with the crc tables, implied by the pristine image: rom6x_of_clear);
   - DFACTS: the per-call MODEL facts at a represented state (dfacts below): the run state's SAFEG, the twins across the
     call (DEQ_DEFLATE), the result facts deflate_call_okg reads, and the result's HDRP (deflate_stmtU's r12 post).
   DFACTS is discharged from the reachable-state invariant (RDI) and the deflate chain (                             
   F0a / F0b at gzhead 0, FG at gzhead <> 0); this file is the option-independent wiring and never re-cuts.
   w-r2 (                     ): the twin of the result is byte-normal (ZdNormW), so dfacts asks for the model
   result's bytes where DREL relates the twin, not for the twin's own bytes.
   w-r3 (                        ): DFACTS returns the twin the run uses (exists ds''), with its DEQs and srep_at at
   the same witnesses, instead of taking any twin: SAFEG is false at a twin whose unread cells are out of range, and
   the discharger picks the normal twin ZdNormT.normT ds'.
   w-r4: DRG is in        's DeflEarly6u.deflate_run6uge form, so one SAFEG (ZdLib2DU.SAFEU) covers the early returns. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.U6AdlerBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6xApi CalleeKits6u DeflEarly6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflPostU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflCallGU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdRdiDeflStmtU.   (* r17 *)
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

#[local] Abbreviation mem := (word -> option byte).

(** the per-call model facts: deflate_call_okg's model premises, then the result's HDRP. [ds] is the model state, [ds']
    its twin in memory, [gh] the gzhead cell's value (the record's address, 0 for Z_NULL) *)
Definition dfacts (SAFEG : gz_header -> deflate_state -> Z -> Prop) (gzh : gz_header) (ds ds' : deflate_state) (gh : Z)
    (zc : ZCall) (flush : Z) : Prop :=
  SAFEG gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call zc)) flush
  /\ snd (deflate_gm gzh ds zc flush) = snd (deflate_gm gzh ds' zc flush)
  /\ ZdDeqU.DEQs (fst (deflate_gm gzh ds zc flush)) (fst (deflate_gm gzh ds' zc flush))
  /\ RefDeflatePost.zpost_ok zc (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush)))
                                (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush))
  /\ ZdRepU.dsk_ranges (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush))
  (* w-r2: the MODEL result's cells are bytes where DREL relates the twin's (the twin of the result is byte-normal) *)
  /\ (forall i, 0 <= i < ds_high_water (fst (deflate_gm gzh ds zc flush)) ->
        0 <= arr_get (ds_window (fst (deflate_gm gzh ds zc flush))) i < 256)
  /\ (forall i, ds_pending_out (fst (deflate_gm gzh ds zc flush)) <= i <
                ds_pending_out (fst (deflate_gm gzh ds zc flush)) + ds_pending (fst (deflate_gm gzh ds zc flush)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc flush))) i < 256)
  /\ (forall i, ds_lit_bufsize (fst (deflate_gm gzh ds zc flush)) <= i <
                ds_lit_bufsize (fst (deflate_gm gzh ds zc flush)) + ds_sym_next (fst (deflate_gm gzh ds zc flush)) ->
        0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds zc flush))) i < 256)
  /\ ZdDeflPostU.dinv_m (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush))
  /\ ZdRepU.dsk_ranges4 (fst (deflate_gm gzh ds zc flush))
  /\ ZdRepU.dsk_legal (fst (deflate_gm gzh ds zc flush))
  /\ ZdRepU.dsk_sym (fst (deflate_gm gzh ds zc flush))
  /\ DeflateHdrpDef.HDRP gzh (fst (deflate_gm gzh ds zc flush)).

(** zd_ret is monotone in its memory post *)
Lemma zd_ret_mono : forall (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (W : list (Z * Z)) (m : mem) (rcv : Z) (P Q : mem -> Prop) (ms' : machine_state),
  (forall m', P m' -> Q m') ->
  ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv P ms' ->
  ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv Q ms'.
Proof.
  intros F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m rcv P Q ms' K H.
  unfold ZdStmt2DU.zd_ret in *.
  destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m'
                 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & HP).
  exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H5|]. split; [exact H6|]. split; [exact H7|]. exact (K m' HP).
Qed.

(** the pristine image below __init_ssp's slot implies ROM6u (its window [adler32_combine's datum, inflate's jump
    table) lies inside) *)
Lemma rom6x_of_clear : forall m : mem, RomRead.rom_clear m AddrU.img_lo AddrU.a___init_ssp_1 -> CalleeKits6u.ROM6u m.
Proof.
  intros m IC i Hi. apply IC. rewrite unsigned_lit by lia. lia.
Qed.

Section DeflTop.
Context {rc : runConstT}.
Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
Hypothesis DRG : forall fx : OP.FPState, @DeflEarly6u.deflate_run6uge fx CalleeKits6u.ROM6u SAFEG.

(** DFACTS: at a represented state (its twin, the twin's memory witnesses) and a call deflate_stmtU admits, some twin
    at the same witnesses has the model facts *)
Hypothesis DFACTS : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt)
    (pv : Z) (z : zstrm) (ds ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) (inb : list Z) (out_cap flush : Z),
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh -> trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  ZArmsD.dslp_deflate_bad (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (zlength inb) out_cap flush = false ->
  DeflateHdrpDef.HDRP (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_comment (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
     /\ (forall l, gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) = Some l ->
           Z.land (gzh_extra_len (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds))) 65535 <= zlength l)) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ dfacts SAFEG (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds ds'' gh (mkZCall inb out_cap z) flush.

(** r17: deflate() keeps the RDI text (ZdRdiDeflStmtU.RDI_DEFLATE,             's item (b)) *)
Hypothesis RDI_DEFL : ZdRdiDeflStmtU.RDI_DEFLATE.
(** r17d: the header table's extra fields are bytes (trep; ZdDeflUnionU.byx_stmtU word for word) *)
Hypothesis BYXT : forall (m : word -> option byte) (t : DslZlib.zt) (LA : list block) HA g, trep m t LA HA ->
  Forall (fun b => 0 <= b < 256) (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) g) with Some l => l | None => [] end).

Theorem deflate_stmtU_of : ZdStmt2DU.deflate_stmtU ZdRepU.srep_def trep.
Proof.
  unfold ZdStmt2DU.deflate_stmtU.
  intros L HA LA t m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         lo pv flush inp outp out_cap inb z ds junk
         SR TR PRE SAP UR ATL PVI CUR BI BYR IL OUT OC OIMG O0 OSP FL GB I0 ISP IAP OAP SP63 PV63 IN63 OUT63 HD HNUL HF.
  pose proof SR as SR0. destruct SR0 as (ds0 & DQ0 & (S & p & gh & SA0) & _ & _ & _).
  destruct PRE as (MI & ST & STK & _ & RA2 & FRM).
  pose proof SR as SRr. destruct SRr as (_ & _ & _ & RR1 & RR2 & RR3 & RRD).   (* r17 *)
  pose proof SA0 as SAz. destruct SAz as (ZSz & _).   (* r17d: the stream's counters *)
  destruct ZSz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI & ZTO & _ & ZDT & _).
  pose proof (RDI_DEFL _ ds z inb out_cap flush (conj RR1 (conj RR2 RR3)) RRD ZTI ZTO ZDT BYR IL OC FL GB HD HNUL
                (fun _ => BYXT m t LA HA (ds_gzhead ds) TR)) as RDQ.
  destruct (DFACTS m L HA LA t pv z ds ds0 S p gh inb out_cap flush SR DQ0 SA0 TR BYR IL OC FL GB HD HNUL)
    as (ds' & DQ & SA & HS & EQR & EQD & ZP & RG & BW & BP & BS & IV & R4 & LG & SY & HD').
  pose proof (ZdDeflCallGU.deflate_call_okg SAFEG CalleeKits6u.ROM6u rom6x_of_clear DRG L HA LA t (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) m F fc
                ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                lo pv flush inp outp out_cap inb z ds junk ds' S p gh
                DQ SA MI ST ltac:(unfold ZdStmtDU.ZD_STACK_U in STK; lia) RA2 FRM SAP UR ATL PVI CUR BI OUT ltac:(lia)
                OIMG O0 OSP ltac:(lia) (or_introl I0) ISP IAP OAP SP63 PV63 IN63 OUT63 eq_refl TR HF HNUL
                HS EQR EQD ZP RG BW BP BS IV R4 LG SY RDQ) as RUN.
  eapply evt_mono; [exact RUN|].
  revert HD'. destruct (deflate_gm (DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds)) ds (mkZCall inb out_cap z) flush)
    as [ds1 zr]. cbn [fst]. intros HD' ms'.
  apply zd_ret_mono. intros m' (A & B & C & D & E & G).
  exact (conj A (conj B (conj C (conj D (conj E (conj G HD')))))).
Qed.

End DeflTop.

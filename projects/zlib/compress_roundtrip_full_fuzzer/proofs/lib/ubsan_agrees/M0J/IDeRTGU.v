(** * W5U.U.IDeRTGU - the U twin (UBSan round-trip image RtImageU) of plain live              (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* mmap-port            (geometry pin;            the one "G switch" package, coordinated by mmap-port): DRAFT of
   M0J/IDeRT's rt_dend_br (unit-d's deflateEnd arm) at the G stream rep: IDeRT's text with
   - W5R's deflateEnd walk at G (W5R/P/Zg_dend2G.deflateEnd_drep2G: DREPqG + dszG, the five frees at the state's
     sizes) in place of Zg_dend2.deflateEnd_drep2;
   - the stream rep at G as section Variables [dsrG] / [dsownG] (as M0J/IDiRTG), with the two facts this arm reads:
     [DSOWN_G] (zlib's five blocks at the sizes the RT state's geometry records; the      's dsownG0 meets it by
     definition) and [DSR_ELIMG] (RtM0DRepU.dsr_elim at G: DREPqG for dREPq, plus dszG at the RT state's geometry).
   Everything else is IDeRT's proof text.  NOT a REPLACE yet (header: unit-d).  NEW (draft). *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr Mem Cells Step FP Frame Ceiling Exec Nodes ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Stdio Prog ZApi ZInst Monad ZHarness ZTarget.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_ifaceP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RF_free_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zs_rtz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_dend2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_dend2G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefDeflSafeI1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefDeflateRel.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Gz Require Import GzRel GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg ubsan_agrees.ZL2.DhRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU RtEnvLXU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Tr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrLeaveU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrEnvU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrRTU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBeRTU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU.
(* mmap-port            (          s1, unit-d's pkg-tot-ud-r1): the G rep carries               's dm0w (M0 modulo the
   output total); the end arm reads only its status. *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU expanded *)
(* kitfix4 alias stage: Module DMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Pure expanded *)
(* kitfix4 alias stage: Module DI6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G expanded *)
(* kitfix4 alias stage: Module DSt5d := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState expanded *)
(* kitfix4 alias stage: Module DRel := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefDeflateRel expanded *)
(* kitfix4 alias stage: Module RCk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk expanded *)
(* kitfix4 alias stage: Module IDe := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU expanded *)
(* kitfix4 alias stage: Module DRW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt expanded *)
Import ListNotations.
Open Scope Z_scope.
Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(** the RT state's geometry sizes (its d_cfg) *)
Definition gWS (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.dg_w_size (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.d_cfg t).
Definition gHS (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.dg_hash_size (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.d_cfg t).
Definition gLB (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.dg_lit_bufsize (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.d_cfg t).

Section DeG.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec cu u2win).
Variable destk : Z.
Hypothesis DESTK : destk = Z_DEFLATEEND_STACK.

(** the stream rep at G (              's,           /       ): the two facts this arm reads *)
Variable dsrG : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt -> mem -> Z -> Prop.
Variable dsownG : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis DSOWN_G : forall (b0 b1 b2 b3 b4 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr) (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt),
  dsownG (Some (b0, b1, b2, b3, b4), t)
  = [(b0, 5968); (b1, gWS t * 2); (b2, gWS t * 2); (b3, gHS t * 2); (b4, gLB t * 4)].
Hypothesis DSR_ELIMG : forall ob t m S, dsrG (ob, t) m S ->
  exists b L sa, ob = Some b /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk_at OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr b L /\ dl_S L = S
    /\ DREPqG m L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa)) /\ dszG sa (gWS t) (gHS t) (gLB t)
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.dm0w sa t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G.dinvq6G sa.

Local Notation call := (call_contract usegs rt_env rt_frame).

(** IDeRTU.rt_dend_specU at the G rep *)
Definition rt_dend_specUG : Prop :=
  forall (Ob : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (ds : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt) (S : Z),
  call Z_DEFLATEEND_A destk (Ob ++ dsownG ds) (zc_dend z ds) [(S, S + 112)] (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr Ob) (fun _ => Ob)
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz S /\ dsrG ds m S
       /\ (exists (nin ain tin nout aout tout : Z) (p1 p2 : list byte),
             rw_cells usegs m S (zs_pub nin ain tin nout aout tout p1 p2))
       /\ bv_unsigned sp <= S /\ (rt_client c s sp S 112 /\ S mod 8 = 0))
    (fun dret _ m' a0' =>
       a0' = rwintU dret /\ - 2 ^ 31 <= dret < 2 ^ 31 /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])).

(** rzc_spec's deflateEnd arm with the blocks there is W5R's program, then the model's answer (IDeRTU.dend_prog) *)
Lemma dend_progG : forall (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk) t,
  zc_dend z (Some b, t) = mbind (deflate_end lops (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU.dbp b)) (fun _ => mret (rt_dend t)).
Proof. intros [[[[b0 b1] b2] b3] b4] t. reflexivity. Qed.

(** the stream's blocks: dsownG in lx_env's terms is W5R's zd_blocksG at the RT state's sizes, reversed *)
Lemma dsownG_perm : forall (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk) t L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk_at OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr b L ->
  Permutation (map rblk (dsownG (Some b, t))) (zd_blocksG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU.dbp b) L (gWS t) (gHS t) (gLB t)).
Proof.
  intros [[[[[p0 a0] [p1 a1]] [p2 a2]] [p3 a3]] [p4 a4]] t L (E0 & E1 & E2 & E3 & E4).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr in *. cbn [snd] in E0, E1, E2, E3, E4. subst.
  rewrite DSOWN_G. unfold zd_blocksG, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU.dbp, rblk. cbn [fst snd map].
  change [(p4, dl_Ab L, gLB t * 4); (p3, dl_Ah L, gHS t * 2); (p2, dl_Ap L, gWS t * 2); (p1, dl_Aw L, gWS t * 2);
          (p0, dl_As L, 5968)]
    with (rev [(p0, dl_As L, 5968); (p1, dl_Aw L, gWS t * 2); (p2, dl_Ap L, gWS t * 2); (p3, dl_Ah L, gHS t * 2);
               (p4, dl_Ab L, gLB t * 4)]).
  apply Permutation_rev.
Qed.

Theorem rt_dend_brG : rt_dend_specUG.
Proof using CE__ RN__ cu u2win destk DESTK dsrG dsownG DSOWN_G DSR_ELIMG.
  unfold rt_dend_specUG, call_contract.
  intros Ob ds S.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as (-> & DSR & (ni & ai & ti & no & ao & to & p1 & p2 & PUB) & SPS & (CLI & S8)).
  destruct ds as [ob t].
  destruct (DSR_ELIMG ob t m S DSR) as (b & L & sa & -> & DB & ES & DRQ & DSZ & DM0 & DINV).
  subst S.
  assert (ENV' : (exists errv, ZLI.lx_env m s (zd_blocksG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU.dbp b) L (gWS t) (gHS t) (gLB t)) (map rblk Ob ++ rc_lb c)
                                 sp tp (rc_b c) lo errv (rc_canary c))
                 /\ lo <= bv_unsigned sp).
  { destruct ENV as ((errv & HP & REST) & LO). split; [| exact LO]. exists errv. split; [| exact REST].
    eapply RHEAP_perm; [exact HP|]. rewrite map_app. apply perm_mid. apply dsownG_perm. exact DB. }
  destruct ENV' as ((errv & ENV') & LOSPe).
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
  assert (SIF : strm_in_frame sp (dl_S L) (rc_b c)).
  { apply (strm_frame c s m _ sp lo (dl_S L) HP); [| exact LOC| exact LOSPe| exact CLI| exact SPS| exact S8].
    intros b0 Hb. apply in_or_app. right. apply in_or_app. right. exact Hb. }
  pose proof DINV as ((DDs & _ & _) & _). destruct DDs as (DW & _). pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.RefDeflateRel.df_status _ DW) as CHK.
  pose proof (deflateEnd_drep2G rfree_spec_proof RHEAP_blocks_nodup_proof RHEAP_block_range_proof RHEAP_frame_proof
                L (gWS t) (gHS t) (gLB t) sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa))
                ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m s (map rblk Ob ++ rc_lb c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU.dbp b) ni ai ti no ao to p1 p2 lo (rc_b c) errv (rc_canary c)
                ENV' PUB DRQ DSZ CHK SIF ltac:(rewrite <- DESTK; exact LOSP) SP16 FRM eq_refl) as W5.
  rewrite dend_progG.
  eapply implM_bind; [exact W5|].
  intros [] s' ms' POST.
  apply implM_ret. apply evt_done.
  unfold deflateEnd_post2 in POST.
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & POST).
  destruct POST as (EMS & PENV & EA0 & (j & J)).
  destruct PENV as ((errv2 & ENV2) & FRM2 & PRES & ESO & EFA).
  unfold gz_post.
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m'.
  split; [exact EMS|]. split; [exact FRM2|].
  split; [exact (env_join0 c s' m' Ob sp tp lo errv2 ENV2 LOSPe)|].
  split.
  { unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
    eapply lx_pres_sub; [exact PRES|]. intros av (NX & HCL). split; [exact NX|].
    destruct HCL as [Hs|[(bb & Hb & Hr)|Hst]];
      [left; exact Hs| right; left; exists bb; split; [apply lb_caller; exact Hb| exact Hr]| right; right; exact Hst]. }
  split.
  { unfold keeps. intros xw Hx.
    pose proof (bv_unsigned_in_range 64 xw) as RX. unfold bv_modulus in RX. cbn in RX.
    set (av := bv_unsigned xw) in *.
    destruct (fp_in Ob av Hx) as (q & Hq & Hr). destruct q as [[qb qa] qn].
    assert (HqL : In (rblk ((qb, qa), qn)) (map rblk Ob ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hq).
    assert (HqL' : In (rblk ((qb, qa), qn)) (zd_blocksG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU.dbp b) L (gWS t) (gHS t) (gLB t) ++ map rblk Ob ++ rc_lb c))
      by (apply in_or_app; right; exact HqL).
    pose proof (RHEAP_block_range_proof _ _ _ _ HP HqL') as (_ & _ & _ & QC & _).
    unfold rblk, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr in QC, Hr. cbn [blk_addr blk_size fst snd] in QC, Hr.
    rewrite <- (wa_unsigned_id xw). apply (PRES av); [lia|].
    split.
    - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. intros [HS|[]]. lia.
    - right. left. exists (rblk ((qb, qa), qn)). split; [exact HqL| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
  cbv beta.
  split.
  { rewrite EA0, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.dm0w_status sa t DM0). unfold rwintU, wint, rt_dend. reflexivity. }
  split.
  { exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDeRTU.rt_dend_range t). }
  exists j. exact J.
Qed.

End DeG.

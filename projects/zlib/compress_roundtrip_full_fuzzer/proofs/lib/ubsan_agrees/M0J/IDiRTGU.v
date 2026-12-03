(** * W5U.U.IDiRTGU - the U twin (UBSan round-trip image RtImageU) of plain live              (unit-d's RT-form compress
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* mmap-port            r2 (the adler split, unit-d        pkg-adl-ud-r1 /                  ): r1          with the
   three exact strings unit-d's            applies to live IDiRT (the pre's exists j52 jdt jrs, its destruct, the
   recast); lands in       's own delta window after the G switch. *)
(* mmap-port            (geometry pin;           s3: IDiRT's G widening is mmap-port's to draft after JD): DRAFT of
   M0J/IDiRT's rt_dinit_br at EVERY setting the round-trip driver can pass to deflateInit2_ (level -1..9, windowBits
   8..15 / -15..-9 / 25..31, memLevel 1..9, strategy 0..4): IDiRT's text with
   - its NAMED premise ((wb = 15 \/ wb = -15 \/ wb = 31) /\ ml = 8) GONE from the pre;
   - its three 15 / 8 walks replaced by W5R/P/Zr_dinitAnyG.deflateInit2_anyG (every setting, one post form
     dinit_postUG at D3Geom.d3_wrap / Chunk.zdefl_level / D3Geom.d3_w) and tr_init at G (W5R/P/Z_tr_initG);
   - rt_dinit's model step at (d3_w wb, ml) ([dinit_progG], D3Geom.d3_init2 as IDiRT's dinit_prog uses it);
   - the stream rep at G (              's,          ) as two section Variables [dsrG] / [dsownG] with the TWO facts
     this arm reads, named so they can be priced: [DSR_INITG] (deflateInit2_'s W5R post at G gives dsrG against RT's
     reset; IDiRT's dsr_init_any / RtM0DRepW.dsr_initW at G) and [DSOWN_INITG] (zlib's five blocks of the reset state
     at the geometry's sizes; RtM0DRepU.dsown at G).
   Everything else is IDiRT's proof text.  When               's G rep lands, the two Variables become its
   definitions and the two Hypotheses its lemmas;           's rt_dinit_spec drops the premise the same way.
   NOT a REPLACE yet (header seats of IDiRT: unit-d,           ,               , mmap-port).  NEW (draft). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr Mem Cells Step FP Frame Ceiling Exec Nodes ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Stdio Prog ZApi ZInst Monad ZHarness.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RMalloc_ifaceP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RF_malloc_spec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.MallocU.RF_free_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Drv_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zs_rtz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_zrd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_m1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dinit_tailS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dinitS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dmodelSG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dinit_tailSG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_initG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dinitAnyG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Gz Require Import GzRel GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtLoop RtMProg DhRt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU RtEnvLXU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Tr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrLeaveU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrEnvU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrRTU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBiRTU.
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU expanded *)
(* kitfix4 alias stage: Module RCk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk expanded *)
(* kitfix4 alias stage: Module D3G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom expanded *)
Import ListNotations.
Open Scope Z_scope.
Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(*         (M0J (b) pass 2): the two IDiRT helpers this text uses, local and verbatim, so the fixed-geometry IDiRT
   (and its 8 plain W5R deflateInit texts at fixed windowBits) stay out of the U closure *)
Module IDi.
  (** RtM2MemDefs.dset_ok *)
  Definition dset_okU (lv wb ml stg : Z) : Prop :=
    -1 <= lv <= 9 /\ 1 <= ml <= 9 /\ 0 <= stg <= 4 /\ (8 <= wb <= 15 \/ -15 <= wb <= -9 \/ 25 <= wb <= 31).
  Lemma rwint_wz : forall x, wz x = wint x.
  Proof. intros x. unfold wint. symmetry. apply Z_to_bv_mod64. Qed.
End IDi.

(** D3Geom's state window at every accepted windowBits: 9..15 *)
Lemma d3_w_rngG : forall wb, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wb_ok wb -> 9 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb <= 15.
Proof.
  intros wb Hw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wb_ok in Hw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w.
  destruct (Z.ltb_spec wb 0); [| destruct (Z.ltb_spec 15 wb)]; cbv zeta;
    match goal with |- context [if ?c =? 8 then _ else _] => destruct (Z.eqb_spec c 8) end; lia.
Qed.

Lemma d3_wrap_rngG : forall wb, 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb <= 2.
Proof. intros wb. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap. destruct (wb <? 0); [lia|]. destruct (15 <? wb); lia. Qed.

Section DiG.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec cu u2win).
Variable distk : Z.
Hypothesis DISTK : distk = Z_DEFLATEINIT_STACK.

(** the stream rep at G (              's,          ): the two facts this arm reads *)
Variable dsrG : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt -> mem -> Z -> Prop.
Variable dsownG : option OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.DSt -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis DSR_INITG : forall (w : Z) (G : N -> Z -> Z) (lv st wb ml : Z) (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk) S As Aw Ap Ah Ab (m : mem),
  0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= st <= 4 -> 9 <= wb <= 15 -> 1 <= ml <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk_at OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr b (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.ZD.mkDL S As Aw Ap Ah Ab 0 0) ->
  DREPqG m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.ZD.mkDL S As Aw Ap Ah Ab 0 0) (dinitGSG_of G w wb ml lv st) (zsGwG w) ->
  dlay_ceilG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.ZD.mkDL S As Aw Ap Ah Ab 0 0) (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)) ->
  dsrG (Some b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.deflate_reset (cf_geom_g w lv wb ml st) w) m S.
Hypothesis DSOWN_INITG : forall (b0 b1 b2 b3 b4 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr) (w lv wb ml st : Z),
  dsownG (Some (b0, b1, b2, b3, b4), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.deflate_reset (cf_geom_g w lv wb ml st) w)
  = [(b0, 5968); (b1, Z.shiftl 1 wb * 2); (b2, Z.shiftl 1 wb * 2); (b3, Z.shiftl 1 (ml + 7) * 2);
     (b4, Z.shiftl 1 (ml + 6) * 4)].

Local Notation call := (call_contract usegs rt_env rt_frame).

(** IDiRTU.rt_dinit_specU with no named premise and the stream rep at G *)
Definition rt_dinit_specUG : Prop :=
  forall (O : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr * Z)) (S lv wb ml stg : Z),
  call Z_DEFLATEINIT2_ distk O (zc_dinit z lv wb ml stg) [(S, S + 112)] (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr O)
    (fun r => if fst r =? 0 then O ++ dsownG (snd r) else O)
    (fun c s m sp a0 a1 a2 a3 a4 a5 a6 a7 =>
       a0 = wz S /\ a1 = wz lv /\ a2 = wz 8 /\ a3 = wz wb /\ a4 = wz ml /\ a5 = wz stg /\ a6 = wz (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x125)%Z)
       /\ a7 = wz 112 /\ (exists j52 jdt jrs, rw_cells usegs m S (zinit_cellsU j52 jdt jrs))
       /\ bv_unsigned sp <= S /\ S + 112 <= 2 ^ 64
       /\ - 2 ^ 31 <= lv < 2 ^ 31 /\ - 2 ^ 31 <= wb < 2 ^ 31 /\ - 2 ^ 31 <= ml < 2 ^ 31 /\ - 2 ^ 31 <= stg < 2 ^ 31
       /\ IDi.dset_okU lv wb ml stg /\ (rt_client c s sp S 112 /\ S mod 8 = 0))
    (fun r s' m' a0' =>
       a0' = rwintU (fst r) /\ - 2 ^ 31 <= fst r < 2 ^ 31
       /\ (fst r = 0 -> dsrG (snd r) m' S /\ zc_dtin z (snd r) = 0 /\ zc_dtout z (snd r) = 0
                       /\ exists (nin nout aout : Z) (p1 p2 : list byte),
                            rw_cells usegs m' S (zs_pub nin 0 (zc_dtin z (snd r)) nout aout (zc_dtout z (snd r)) p1 p2))
       /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])).

(** the model's init at every accepted setting: RT's clean reset at (d3_w wb, ml) after M1's five allocations *)
Lemma dinit_progG : forall lv wb ml st, -1 <= lv <= 9 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wb_ok wb -> 1 <= ml <= 9 -> 0 <= st <= 4 ->
  zc_dinit z lv wb ml st
  = mbind (dalloc_s' wb ml)
      (fun b => mret (0, (Some b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.deflate_reset (cf_geom_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk.zdefl_level lv) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) ml st)
                                   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb)))).
Proof.
  intros lv wb ml st Hl Hw Hm Hs. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec. cbn [zc_dinit]. unfold rt_dinit, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.defl_new.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_init2 lv wb ml st Hl Hw Hm Hs). reflexivity.
Qed.

Theorem rt_dinit_brG : rt_dinit_specUG.
Proof using CE__ RN__ cu u2win distk DISTK dsrG dsownG DSR_INITG DSOWN_INITG.
  unfold rt_dinit_specUG, call_contract.
  intros O S lv wb ml stg.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as (-> & -> & -> & -> & -> & -> & -> & -> & (j52 & jdt & jrs & ZI) & SPS & S64 & RLV & RWB & RML & RST & DOK
                   & (CLI & S8)).
  destruct DOK as (DL & DM & DS & DW).
  assert (HWB : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wb_ok wb) by exact DW.
  destruct (env_split0 c s m O sp tp lo ENV) as ((errv & ENV') & LOSPe).
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
  assert (SIF : strm_in_frame sp S (rc_b c)).
  { apply (strm_frame c s m _ sp lo S HP); [| exact LOC| exact LOSPe| exact CLI| exact SPS| exact S8].
    intros b Hb. cbn [app]. apply in_or_app. right. exact Hb. }
  destruct (zinit_recast m S j52 jdt jrs ZI) as (ti & no & ao & to & p1 & p2 & jmsg & jstate & j24 & ZS).
  (* the walk at every setting, its post in one form *)
  assert (W5 : implM usegs (dalloc_s' wb ml) s
                 (dinit_postUG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk.zdefl_level lv) stg (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) ml
                    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s
                    (map rblk O ++ rc_lb c) S 0 0 no ao p1 p2 lo (rc_b c) (rc_canary c) m)
                 (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz lv) (wz 8) (wz wb) (wz ml) (wz stg) (wz (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x125)%Z)) (wz 112)
                          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz Z_DEFLATEINIT2_) fc None m (seg_rom usegs))).
  { pose proof (deflateInit2_anyG rmalloc_spec RHEAP_blocks_nodup_proof RHEAP_block_range_proof
                  RHEAP_blocks_disjoint_proof RHEAP_frame_proof tr_init_specG lv wb ml stg DL HWB DM DS) as W.
    unfold deflateInit2_stmtAnyG in W.
    exact (W ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz lv) (wz 8) (wz wb) (wz ml) (wz stg) (wz (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x125)%Z)) (wz 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s (map rblk O ++ rc_lb c) S 0 0 ti no ao to p1 p2 jmsg jstate j24 lo (rc_b c) errv (rc_canary c)
             ENV' ZS SIF ltac:(rewrite <- DISTK; exact LOSP) SP16 FRM eq_refl (IDi.rwint_wz lv) eq_refl eq_refl eq_refl
             eq_refl eq_refl eq_refl). }
  rewrite (dinit_progG lv wb ml stg DL HWB DM DS).
  eapply implM_bind; [exact W5|].
  intros b s' ms' POST.
  apply implM_ret. apply evt_done.
  destruct b as [[[[[ps As] [pw Aw]] [pp Ap]] [ph Ah]] [pb Ab]].
  unfold dinit_postUG in POST.
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & EMS & POST).
  destruct POST as (G & PENV & EA0 & PUB' & DRQ & DSZ & DCEIL).
  destruct PENV as ((errv2 & ENV2) & FRM2 & PRES & ESO & EFA).
  set (b := ((ps, As), (pw, Aw), (pp, Ap), (ph, Ah), (pb, Ab)) : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.dblk).
  assert (DSR1 : dsrG (Some b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.deflate_reset (cf_geom_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk.zdefl_level lv) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) ml stg)
                                                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb)) m' S).
  { apply (DSR_INITG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb) G (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk.zdefl_level lv) stg (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) ml b S As Aw Ap Ah Ab m');
      [exact (d3_wrap_rngG wb) |unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk.zdefl_level; destruct (Z.eqb_spec lv (-1)); lia| exact DS
      | exact (d3_w_rngG wb HWB) | exact DM | | exact DRQ| exact DCEIL].
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk_at, b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr. cbn [snd dl_As dl_Aw dl_Ap dl_Ah dl_Ab].
    repeat split; reflexivity. }
  unfold gz_post.
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m'.
  split; [exact EMS|]. split; [exact FRM2|].
  split.
  { cbn [fst snd Z.eqb]. split; [| exact LOSPe]. exists errv2. destruct ENV2 as (HP2 & REST2). split; [| exact REST2].
    eapply RHEAP_perm; [exact HP2|].
    change (blk5_blocksG (ps, pw, pp, ph, pb) As Aw Ap Ah Ab (Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb)) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)))
      with [(pb, Ab, Z.shiftl 1 (ml + 6) * 4); (ph, Ah, Z.shiftl 1 (ml + 7) * 2); (pp, Ap, Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2);
            (pw, Aw, Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2); (ps, As, 5968)].
    rewrite map_app.
    rewrite (DSOWN_INITG (ps, As) (pw, Aw) (pp, Ap) (ph, Ah) (pb, Ab) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk.zdefl_level lv) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) ml stg).
    change (map rblk [((ps, As), 5968); ((pw, Aw), Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2); ((pp, Ap), Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2);
                      ((ph, Ah), Z.shiftl 1 (ml + 7) * 2); ((pb, Ab), Z.shiftl 1 (ml + 6) * 4)])
      with [(ps, As, 5968); (pw, Aw, Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2); (pp, Ap, Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2);
            (ph, Ah, Z.shiftl 1 (ml + 7) * 2); (pb, Ab, Z.shiftl 1 (ml + 6) * 4)].
    apply Permutation_sym. apply perm_mid.
    change [(pb, Ab, Z.shiftl 1 (ml + 6) * 4); (ph, Ah, Z.shiftl 1 (ml + 7) * 2); (pp, Ap, Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2);
            (pw, Aw, Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2); (ps, As, 5968)]
      with (rev [(ps, As, 5968); (pw, Aw, Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2); (pp, Ap, Z.shiftl 1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) * 2);
                 (ph, Ah, Z.shiftl 1 (ml + 7) * 2); (pb, Ab, Z.shiftl 1 (ml + 6) * 4)]).
    apply Permutation_rev. }
  split.
  { unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
    eapply lx_pres_sub; [exact PRES|]. intros av (NX & HCL). split; [exact NX|].
    destruct HCL as [Hs|[(bb & Hb & Hr)|Hst]];
      [left; exact Hs| right; left; exists bb; split; [apply lb_caller; exact Hb| exact Hr]| right; right; exact Hst]. }
  split.
  { unfold keeps. intros xw Hx.
    pose proof (bv_unsigned_in_range 64 xw) as RX. unfold bv_modulus in RX. cbn in RX.
    set (av := bv_unsigned xw) in *.
    destruct (fp_in O av Hx) as (q & Hq & Hr). destruct q as [[qb qa] qn].
    assert (HqL : In (rblk ((qb, qa), qn)) (map rblk O ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hq).
    pose proof (RHEAP_block_range_proof _ _ _ _ HP HqL) as (_ & _ & _ & QC & _).
    unfold rblk, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gaddr in QC, Hr. cbn [blk_addr blk_size fst snd] in QC, Hr.
    rewrite <- (wa_unsigned_id xw). apply (PRES av); [lia|].
    split.
    - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. intros [HS|[]]. lia.
    - right. left. exists (rblk ((qb, qa), qn)). split; [exact HqL| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
  cbv beta. cbn [fst snd].
  split; [rewrite EA0; reflexivity|].
  split; [lia|].
  assert (ET0 : zc_dtin z (Some b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.deflate_reset (cf_geom_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk.zdefl_level lv) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) ml stg)
                                                       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb)) = 0)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec; cbn [zc_dtin snd]; reflexivity).
  assert (EO0 : zc_dtout z (Some b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.RDf.deflate_reset (cf_geom_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk.zdefl_level lv) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_w wb) ml stg)
                                                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.D3Geom.d3_wrap wb)) = 0)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec; cbn [zc_dtout snd]; reflexivity).
  split.
  { intros _. split; [exact DSR1|]. rewrite ET0, EO0. split; [reflexivity|]. split; [reflexivity|].
    exists 0, no, ao, p1, p2. exact PUB'. }
  destruct DRQ as ((p3 & resv & ZQ) & _).
  pose proof (proj2 (Malloc_ifaceP.rw_cells_app usegs m' S _ _) (conj PUB' ZQ)) as ALL.
  destruct (rw_cells_forget usegs m' _ _ ALL) as (jj & Hj). exists jj. exact Hj.
Qed.

End DiG.

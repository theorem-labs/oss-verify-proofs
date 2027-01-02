(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk Mem Frame Cells Bytes RunConst Arr MState InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require AstrOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzMemsetLawAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA StackA RTlsA ShadowA ShadowWrA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AMemsetW AsanMemset6a GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU LibRepA A_minvA KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfFillMemoryAU
  GzipPrintfPrefixAU GzipPrintfPrepareAU GzipPrintfNoteAU FileArrayCellsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module M := AMemsetW.
Module P := GzipPrintfPrefixAU.
Module Region := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation wz := (Z_to_bv 64).
Local Notation astr := AddrAUS.d_sc_astr.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation state := GzipPrintfNoteAU.state.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation footprint := ExecF.footprint.

Lemma first segs m a n bytes :
  (0<n)%nat -> rw_cells segs m a [CB n bytes] ->
  exists v, 0<=v<256 /\ rw_cells segs m a [C1 (Z_to_bv 8 v)].
Proof.
  intros pos [[wf data] (low & high & writable)].
  cbn [cells_wf cell_wf] in wf. destruct wf as [len _].
  destruct bytes as [|b rest]; [cbn in len;lia|].
  exists (bv_unsigned b). split; [exact (bv_unsigned_in_range 8 b)|].
  assert (vb: Z_to_bv 8 (bv_unsigned b)=b) by (apply bv_eq;rewrite Z_to_bv_unsigned;apply bv_wrap_small,bv_unsigned_in_range).
  rewrite vb. split;[split|].
  - cbn; tauto.
  - cbn [cells_bytes cbytes] in data |- *. rewrite ?app_nil_r in data |- *.
    change (b::rest) with ([b]++rest) in data. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) data)).
  - cbn [cells_size csize] in *. split;[exact low|]. split; [lia|]. intros; apply writable; lia.
Qed.

Section Fill.
  Context {rc:runConstT}.
  Variables (F:actxA) (FB:Z) (R:footprint).
  Variables (handle r7 raw number ptr:Z).
  Variables (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
  Local Notation regs r5 u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 :=
    (arm_regsSAU F FB r5 (wz P.fill_return) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7
       (wz handle) (wz r7) (wz raw) (wz number) (wz ptr) (wz (V_A F)) u3 u4 u5 u6).
  Definition writes := [(ac_s1 F-2224,ac_s1 F);(astr,astr+40001)].
  Definition filled m ms := exists u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 mx,
      ms=MS (regs (wz (astr+40960)) u0 u1 u2 (wz 40960) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6)
         fr (wz P.class_start) fc None mx (seg_rom psegsAUS) /\
      munch writes m mx /\ wmono psegsAUS m mx /\ mem_inv psegsAUS mx /\ stk psegsAUS mx (ac_lo F) (ac_s1 F) /\
      rw_cells psegsAUS mx astr [CB 40001 (repeat (Z_to_bv 8 65) (Z.to_nat 40000) ++ [Z_to_bv 8 0])].

  Theorem native d s m c lo mid sv :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
    state F FB R d s m c lo mid sv -> invariant m ->
    evtF psegsAUS R (filled m)
      (MS (regs (wz astr) t0 t1 t2 (wz astr) (wz 65) (wz 40000) a3 a4 a5 a6 a7 t3 t4 t5 t6)
        fr (wz AddrAUS.f___asan_memset) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ctx esp (fp & mc & _ & _) (bytes & whole & _).
    destruct (proj1 (A_minvA.MemInvAc_iff LibRepFullA.librepFullA LibRepA.hpA AI _ _ _ _ _ _) mc)
      as (la & lb & er & mo).
    pose proof mo as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _ & rt & _ & _ & _ & glob & _).
    destruct (GzMemsetLawAU.gzc_rt_memset_lawA m rt) as (got & base & layout & ro1 & ro2 & ro3).
    destruct (FileArrayCellsAU.rw_cells_CB_split3_29 m astr 40001 40000 1 bytes ltac:(rewrite Nat.add_1_r;apply Nat.le_refl) whole)
      as (prefix & last & _).
    change (rw_cells psegsAUS m (astr+40000) [CB 1 (firstn 1 (skipn 40000 bytes))]) in last.
    destruct ctx as (align & floor & room & ab & ceiling & _ & _ & atop & _).
    pose proof (@ATOP_lo rc) as low. unfold ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *.
    change (stk psegsAUS m (ac_lo F) (ac_sp F)) in stack.
    pose proof (proj1 (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) stack ltac:(lia))) as lower.
    pose proof fp as (stackfp & _ & img & shadowfp & _).
    pose proof (GlobShzTopSAU.gs_tabTopSAU m glob) as table.
    assert (row: In (astr,40001) GlobShzA.ASAN_GLOBALS_A).
    { assert (yes:existsb (fun g=>andb (Z.eqb (fst g) astr) (Z.eqb (snd g) 40001)) GlobShzA.ASAN_GLOBALS_A=true) by (vm_compute;reflexivity).
      apply existsb_exists in yes as ([x y] & hit & eq). apply andb_prop in eq as [x' y'].
      apply Z.eqb_eq in x',y'. cbn in x',y'. now subst x y. }
    assert (nrel:~GlobShzA.relro_globA astr) by (unfold GlobShzA.relro_globA; vm_compute; intuition discriminate).
    destruct (GlobShzA.glob_okA m _ _ table row nrel) as (shz & rng0 & _ & rlo & rhi & rlo64 & rhi64 & lo' & hi' & shw).
    pose proof (AsanMemset6a.am_unpoisoned_of_shz m astr 40001 ltac:(lia) ltac:(lia) ltac:(lia) shz) as unpoison.
    assert (window:exists x y,x mod 64=0 /\ y mod 64=0 /\ x<=astr /\ astr+40000<=y /\ ShadowWrA.shw psegsAUS m x (y-x))
      by (exists rlo,rhi;split;[exact rlo64|];split;[exact rhi64|];split;[exact lo'|];split;[lia|exact shw]).
    destruct (AsanMemset6a.am_win m astr 40000 ltac:(lia) ltac:(lia) ltac:(lia) window) as (cover & writable).
    change (64*(astr/64)) with astr in cover,writable.
    change (64*((astr+40000+63)/64)) with (astr+40000) in cover,writable.
    unfold arm_regsSAU. eapply evtF_cut.
    { eapply (M.amemset_spec R (wz P.fill_return) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
        (wz astr) (wz 65) (wz 40000) a3 a4 a5 a6 a7 (wz FB) (wz (shadow_of FB)) (wz FB) (wz astr) (wz handle) (wz r7) (wz raw)
        (wz number) (wz ptr) (wz (V_A F)) t3 t4 t5 t6 fr fc m (ac_lo F) (firstn 40000 bytes) astr (astr+40000)).
      all: rewrite ?(unsigned_lit (ac_s1 F)),?(unsigned_lit astr),?(unsigned_lit 40000) by lia.
      - exact mi.
      - exact lower.
      - lia.
      - unfold Shadow.KHIGH; lia.
      - exact got.
      - exact base.
      - exact layout.
      - exact ro1.
      - exact ro2.
      - exact ro3.
      - exact prefix.
      - left; lia.
      - apply AsanMemset6a.am_app_blk; [lia|unfold amem_rng in *;lia].
      - eapply Shadow.unpoisoned_sub;[exact unpoison|lia|lia].
      - lia.
      - repeat split; unfold Shadow.KEND; try (vm_compute;reflexivity); lia.
      - exact writable.
      - exact img.
      - change (rng R (ac_lo F) (Region.al_top (ac_L F)-ac_lo F)) in stackfp.
        eapply rng_sub';[exact stackfp|lia].
      - eapply rng_sub';[exact img|lia].
      - eapply rng_sub';[exact shadowfp|unfold shad,ASHOFF,shadow_of,SHB;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2^3) with 8;Z.div_mod_to_equations;lia]. }
    intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & -> & mu & wm & mix & stx & body).
    change (munch [(bv_unsigned (wz (ac_s1 F))-2224,bv_unsigned (wz (ac_s1 F)));
      (bv_unsigned (wz astr),bv_unsigned (wz astr)+bv_unsigned (wz 40000))] m mx) in mu.
    rewrite !(unsigned_lit (ac_s1 F)),!(unsigned_lit astr),!(unsigned_lit 40000) in mu by lia.
    rewrite (unsigned_lit (ac_s1 F)) in stx by lia.
    rewrite (unsigned_lit astr),!(unsigned_lit 40000),(unsigned_lit 65) in body by lia.
    change (munch [(ac_s1 F-2224,ac_s1 F);(astr,astr+40000)] m mx) in mu.
    rewrite (ret_pc_even P.fill_return) by (vm_compute;intuition congruence).
    assert (end_cell:rw_cells psegsAUS mx (astr+40000) [CB 1 (firstn 1 (skipn 40000 bytes))]).
    { eapply rw_cells_transport;[exact last|exact mu|exact wm|]. cbn [disjoint_from cells_size csize]. repeat split;try exact I;lia. }
    destruct (first psegsAUS mx (astr+40000) 1 _ ltac:(lia) end_cell) as (old & _ & terminal).
    eapply GzipPrintfPrepareAU.terminate;[exact mix|exact terminal|exact img|].
    intros my tail_mu tail_wm miy final. apply evtF_done.
    exists u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,my. split;[reflexivity|].
    split.
    { eapply munch_trans.
      - eapply munch_weaken;[|exact mu]. intros x (saway & away & _). cbn [outside]. split;[exact saway|]. split;[|exact I]. intros [a b];apply away;lia.
      - eapply munch_weaken;[|exact tail_mu]. intros x (_ & away & _). cbn [outside]. split;[|exact I]. intros [a b];apply away;lia. }
    split;[eapply wmono_trans;eassumption|]. split;[exact miy|]. split.
    { eapply stk_transport_disjoint;[exact stx|exact tail_mu|exact tail_wm|]. cbn [disjoint_from];repeat split;try exact I;lia. }
    assert (prefix':rw_cells psegsAUS my astr [CB (Z.to_nat 40000) (repeat (Z_to_bv 8 65) (Z.to_nat 40000))]).
    { eapply rw_cells_transport;[exact body|exact tail_mu|exact tail_wm|]. cbn [disjoint_from cells_size csize]. change (Z.of_nat (Z.to_nat 40000+0)) with 40000. repeat split;try exact I;lia. }
    pose proof (proj2 (rw_cells_app psegsAUS my astr [_] _) (conj prefix' final)) as both.
    eapply InitMem.rw_cells_recast; [exact both| | |].
    - cbn [cells_wf cell_wf]. split; [rewrite length_app,repeat_length;reflexivity|exact I].
    - cbn [cells_bytes cbytes]. now rewrite !app_nil_r.
    - reflexivity.
  Qed.
End Fill.

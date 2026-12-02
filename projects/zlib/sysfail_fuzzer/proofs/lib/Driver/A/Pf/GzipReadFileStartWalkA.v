(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem Cells Walk Arr ZBridge FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AImg F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShzBandSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadEofA GzipReadBufferedA
  GzipReadFetchA GzipReadFileEntryA.
Import ListNotations. Open Scope Z_scope.
Module F := GzipReadFrameA.
Module File := GzipReadFileEntryA.
Local Notation wz := (Z_to_bv 64).
Local Notation errno := GzCallInstSA.gzc_errno_addrA.

 
Lemma store_zero m m' a : AddrAS.img_hi<=a ->
  rw_cells psegsAS m a [C4 (wz 0)] -> rw_cells psegsAS m' a [C4 (wz 0)] ->
  munch [(a,a+4)] m m' -> munch [] m m'.
Proof.
  intros lower ((_ & _ & _ & first) & _) ((_ & _ & _ & last) & _) change x _.
  destruct (Z_lt_ge_dec (bv_unsigned x) a);[apply change;cbn [outside];lia|].
  destruct (Z_lt_ge_dec (bv_unsigned x) (a+4));[|apply change;cbn [outside];lia].
  set (i:=Z.to_nat (bv_unsigned x-a)). assert (valid:(i<4)%nat) by (unfold i;lia).
  specialize (first i valid);specialize (last i valid).
  replace (a+Z.of_nat i) with (bv_unsigned x) in first,last by (unfold i;lia).
  unfold wa in first,last. rewrite Z_to_bv_bv_unsigned,ref_mrd_overlay in first,last by (right;lia). congruence.
Qed.

 
Lemma load p len sz dest r2 r4 r8 r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R SP lo j0 j8 j56 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 old :
  let frame:=F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  F.grd_st_preA p m R SP lo frame -> 0<len<2^31 -> 0<=sz -> 2*sz<=len ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+88) [C4 (wz 0)] ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] -> rw_cells psegsAS m (p+40) [C4 (wz sz)] ->
  rw_cells psegsAS m (p+76) [C4 old] ->
  evtF psegsAS R (fun ms=>exists m2,
    ms=F.grd_ms2A AddrAS.f___errno_location p (wz len) dest (wz len) (wz len) r8 (wz 0)
       (wz (AddrAS.f_gz_read+1224)) gp tp t0 t1 t2 (wz (p+76)) (wz 1) (wz 1) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m2 SP /\
    rw_cells psegsAS m2 (p+76) [C4 (wz 0)] /\ munch [(p+76,p+80)] m m2 /\ F.grd_st_postA m m2 SP lo frame)
  (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 dest r4 (wz len) r8 r9 link gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros frame ready width nonneg direct have eof how size again.
  pose proof ready as (_ & (_ & _ & _ & _ & foot) & _).
  eapply evtF_cut;[eapply GzipReadEofA.gz_read_loop_nohave_noeof_walkA; eassumption|]. intros ms ->.
  eapply evtF_cut;[eapply GzipReadFetchA.gz_read_mode_direct_walkA with (sz:=sz)(hw:=1);first [eassumption|lia]|].
  intros ms ->. eapply evtF_cut;[eapply GzipReadFetchA.gz_read_direct_load_walkA;exact foot|].
  intros ms ->. eapply File.gz_read_load_start_walkA;[exact ready|exact again].
Qed.

Lemma errno_return p len dest r8 gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m R SP lo
    j0 j8 j56 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ev :
  let E:=errno tp in let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  F.grd_st_preA p m R SP lo (F.grd_spill2A j0 j8 j56 p++saved) -> rw_cells psegsAS m E [C4 (wz ev)] ->
  File.grd_errnoA p E m R SP ->
  evtF psegsAS R (fun ms=>exists b1 b2 mf,
    ms=F.grd_ms2A (AddrAS.f_gz_read+1256) p (wz len) dest (wz len) (wz len) r8 (wz 0)
       (wz (AddrAS.f_gz_read+1224)) gp tp t0 t1 t2 (wz E) b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf SP /\
    rw_cells psegsAS mf E [C4 (wz 0)] /\ munch [(SP-272,SP);(E,E+4)] m mf /\
    F.grd_st_postA m mf SP lo (File.grd_spill3A j0 p E++saved))
  (F.grd_ms2A AddrAS.f___errno_location p (wz len) dest (wz len) (wz len) r8 (wz 0)
       (wz (AddrAS.f_gz_read+1224)) gp tp t0 t1 t2 (wz (p+76)) (wz 1) (wz 1) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros E saved ready err geo. pose proof ready as (_ & (_ & _ & _ & _ & foot) & _).
  eapply evtF_cut;[unfold F.grd_ms2A,F.grd_ms0A;eapply F_errno_location.errno_location_spec;exact (proj1 foot)|].
  intros ms ->. change AImg.asegs with psegsAS.
  rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
  eapply File.gz_read_errno_ret_walkA;[exact ready|exact err|exact geo].
Qed.

Lemma start ra sp gp tp t0 t1 t2 s0 s1 a0 dest a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc m p n sz R lo ev :
  let SP:=bv_unsigned sp in let E:=errno tp in
  F.grd_entry_preA a0 sp p 0 m R lo -> AddrAS.img_hi<=p -> 0<n<2^31 -> 0<=sz -> 2*sz<=n ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+88) [C4 (wz 0)] ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] -> rw_cells psegsAS m (p+40) [C4 (wz sz)] ->
  rw_cells psegsAS m (p+76) [C4 (wz 0)] -> rw_cells psegsAS m E [C4 (wz ev)] ->
  File.grd_errnoA p E m R SP ->
  evtF psegsAS R (fun ms=>exists b1 b2 b3 b4 b5 j0 mf,
    ms=F.grd_ms2A (AddrAS.f_gz_read+1256) p (wz n) dest (wz n) (wz n) (wz 0) (wz 0)
      (wz (AddrAS.f_gz_read+1224)) gp tp t0 t1 t2 (wz E) b1 b2 b3 b4 b5 a6 a7 t3 t4 t5 t6 fr fc mf SP /\
    rw_cells psegsAS mf E [C4 (wz 0)] /\ munch [(SP-272,SP);(E,E+4)] m mf /\
    F.grd_st_postA m mf SP lo (File.grd_spill3A j0 p E ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
  (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 dest (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP E entry high width nonneg direct have eof how size again err errno_ready.
  eapply GzipReadBufferedA.start;[exact entry|lia|].
  intros b0 b1 b2 b3 b4 b5 j0 j8 j56 m1 change1 wm1 ready. fold SP in change1,ready |- *.
  pose proof ready as (block & (_ & _ & _ & geo & foot) & apart & blockfp).
  assert (keep:forall a cs, p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
    rw_cells psegsAS m a cs -> rw_cells psegsAS m1 a cs).
  { intros a cs low upper orig. eapply rw_cells_transport;[exact orig|exact change1|exact wm1|].
    cbn [disjoint_from];intuition lia. }
  assert (again1:rw_cells psegsAS m1 (p+76) [C4 (wz 0)]) by (apply keep;[lia|cbn;lia|exact again]).
  eapply evtF_cut;[eapply load with (sz:=sz)(lo:=lo);first [eassumption|eapply keep;[lia|cbn;lia|eassumption]]|].
  intros ms (m2 & -> & again2 & store & frame & inv & stack & wm2).
  replace (p+80) with (p+76+4) in store by lia.
  pose proof (store_zero m1 m2 (p+76) ltac:(lia) again1 again2 store) as unchanged.
  assert (change2:munch [(SP-272,SP)] m m2).
  { eapply munch_trans;[exact change1|]. intros x _;apply unchanged;exact I. }
  pose proof (wmono_trans _ _ _ _ wm1 wm2) as wm.
  assert (ready2:F.grd_st_preA p m2 R SP lo
    (F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { split;[eapply GzipReadBufferedA.stack_keeps_block with (m:=m1);[lia|exact geo|exact block|intros x _;apply unchanged;exact I]|].
    exact (conj (conj frame (conj stack (conj inv (conj geo foot)))) (conj apart blockfp)). }
  destruct errno_ready as (shadow & alg & area & away & object & range & srange).
  assert (err2:rw_cells psegsAS m2 E [C4 (wz ev)]).
  { eapply rw_cells_transport;[exact err|exact change2|exact wm|]. cbn [disjoint_from];intuition lia. }
  assert (shadow2:shz psegsAS m2 E 4).
  { eapply ShzBandSA.shz_munch_bandSA;[exact shadow|exact change2| | |lia|].
    - constructor;[|constructor]. unfold amem_rng;cbn [fst snd];destruct geo as (_ & _ & upper & lower & _);lia.
    - unfold amem_rng,HIGHMEM_LO,SHB in area;lia.
    - unfold amem_rng,SHB in area;lia. }
  eapply evtF_mono;[eapply errno_return;[exact ready2|exact err2|
    exact (conj shadow2 (conj alg (conj area (conj away (conj object (conj range srange))))))]|].
  intros ms (y1 & y2 & mf & -> & zero & written & fr' & inv' & stack' & wm').
  exists y1,y2,b3,b4,b5,j0,mf. split;[reflexivity|]. split;[exact zero|]. split.
  - eapply munch_trans;[|exact written]. intros x away';apply change2;cbn [outside] in *;tauto.
  - exact (conj fr' (conj inv' (conj stack' (wmono_trans _ _ _ _ wm wm')))).
Qed.

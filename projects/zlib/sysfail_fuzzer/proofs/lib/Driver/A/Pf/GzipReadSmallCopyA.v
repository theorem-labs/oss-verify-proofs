(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Walk Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadEofA GzipReadEntryA
  GzipReadFetchA GzipFetchSeriousA GzRdOpsNrLeafPfA GzipBulkFetchReturnA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module E := GzipReadEofA.
Module Fetch := GzipReadFetchA.
Module N := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).

 
Lemma call p len sz dest r2 r4 total r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
   t3 t4 t5 t6 fr fc m R SP lo j0 j8 j56 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let frame:=F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  F.grd_st_preA p m R SP lo frame -> 0<len<2^31 -> 0<=sz<2^31 -> len<2*sz ->
  rw_cells psegsAS m p [C4 (wz 0)] ->
  (rw_cells psegsAS m (p+88) [C4 (wz 0)] \/ exists ef ain,
    rw_cells psegsAS m (p+88) [C4 (wz ef)] /\ -2^31<=ef<2^31 /\ ef<>0 /\
    rw_cells psegsAS m (p+144) [C4 (wz ain)] /\ 0<ain<2^31) ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] -> rw_cells psegsAS m (p+40) [C4 (wz sz)] ->
  evtF psegsAS R (fun ms=>exists b1,ms=F.grd_ms2A AddrAS.f_gz_fetch p (wz len) dest (wz len) (wz len)
    total (wz 0) (wz (AddrAS.f_gz_read+1176)) gp tp t0 t1 t2 (wz p) b1 (wz 1) a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m SP)
   (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 dest r4 (wz len) total r9 link gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros frame ready width size small have readable how field.
  destruct readable as [eof|(ef & ain & eof & er & ne & input & ir)].
  - eapply evtF_cut;[eapply E.gz_read_loop_nohave_noeof_walkA;eassumption|].
    intros ms ->. eapply Fetch.gz_read_mode_fetch_small_walkA with (sz:=sz);first [eassumption|lia].
  - eapply evtF_cut;[eapply E.gz_read_loop_nohave_pend_walkA;eassumption|].
    intros ms ->. eapply Fetch.gz_read_mode_fetch_small_walkA with (sz:=sz);first [eassumption|lia].
Qed.

 
Lemma returned p len hv ret dest total link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R SP :
  0<len<2^31 -> (ret=0 \/ ret= -1) ->
  (ret= -1 -> gz_blkA m p /\ gz_fpA R p /\ rw_cells psegsAS m p [C4 (wz hv)] /\ 0<=hv<2^31) ->
  N.nrl_fpA R 272 SP ->
  evtF psegsAS R (fun ms=>exists b0,
     ms=F.grd_ms2A (AddrAS.f_gz_read+(if ((ret=? -1) && (hv=?0))%bool then 1876 else 848))
       p (wz len) dest (wz len) (wz len) total (wz 0) link gp tp t0 t1 t2
       b0 (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP)
    (F.grd_ms2A (AddrAS.f_gz_read+1176) p (wz len) dest (wz len) (wz len) total (wz 0) link
       gp tp t0 t1 t2 (wz ret) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof. apply GzipBulkFetchReturnA.returned. Qed.

 
Theorem serious p len sz err dest r2 r4 total r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
   t3 t4 t5 t6 fr fc m R SP lo j0 j8 j56 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let frame:=F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let q:=SP + -272 in
  F.grd_st_preA p m R SP lo frame -> 0<len<2^31 -> 0<=sz<2^31 -> len<2*sz ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+88) [C4 (wz 0)] ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] -> rw_cells psegsAS m (p+40) [C4 (wz sz)] ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> rw_cells psegsAS m (p+76) [C4 (wz 0)] ->
  -2^31<=err<2^31 -> err<>0 -> err<> -5 ->
  shbase_ok psegsAS m -> N.nrl_geoA 208 q lo -> N.nrl_fpA R 208 q -> (p+248<=q-208 \/ SP<=p) ->
  evtF psegsAS R (fun ms=>exists mf,
    ms=MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 total (wz (-1)) (wz 1) a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
    munch [(q-208,q)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
   (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 dest r4 (wz len) total r9 link gp tp t0 t1 t2
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros frame q ready width size small empty eof how field error again er ne0 ne5 base innergeo innerfp sep.
  pose proof ready as (block & (saved & free & valid & geo & foot) & apart & fp).
  eapply evtF_cut;[eapply call;first [eassumption|left;exact eof]|].
  intros ms (b1 & ->).
  eapply evtF_cut.
  - unfold F.grd_ms2A,F.grd_ms0A. eapply GzipFetchSeriousA.read;first [eassumption|unfold q in *;lia].
  - intros ms (mf & -> & writes & wm & valid' & free'). fold q in writes,free'.
    rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
    assert (keep:forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 ->
      rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs).
    { intros a cs low upper orig. eapply rw_cells_transport;[exact orig|exact writes|exact wm|].
      cbn [disjoint_from]. unfold q in *;intuition lia. }
    assert (block':gz_blkA mf p).
    { pose proof block as (_ & _ & bounds). unfold amem_rng,HIGHMEM_LO in bounds.
      pose proof innergeo as (_ & _ & _ & floor & _).
      eapply gz_blkA_munch;[lia| |exact block|exact writes]. intros x below;cbn [outside];intuition lia. }
    assert (saved':rw_cells psegsAS mf q frame).
    { eapply rw_cells_transport;[exact saved|exact writes|exact wm|]. cbn [disjoint_from];intuition lia. }
    assert (ready':F.grd_st_preA p mf R SP lo frame)
      by exact (conj block' (conj (conj saved' (conj free' (conj valid' (conj geo foot)))) (conj apart fp))).
    assert (have':rw_cells psegsAS mf p [C4 (wz 0)]) by (eapply keep;[lia|cbn;lia|exact empty]).
    assert (zero:0<=0<2^31) by lia.
    eapply evtF_cut;[eapply returned with (p:=p)(len:=len)(ret:=-1)(hv:=0)(SP:=SP);[exact width|right;reflexivity|
       intros _;exact (conj block' (conj fp (conj have' zero)))|exact foot]|].
    intros ms (b0 & ->). cbn [Z.eqb andb].
    eapply evtF_cut;[eapply E.gz_read_tail_noeof_walkA;[exact ready'|eapply keep;[lia|cbn;lia|exact eof]]|].
    intros ms ->. destruct (F.grd_spill2_mergeA _ _ _ _ _ _ _ saved') as (j & merged).
    eapply evtF_mono;[eapply GzipReadEntryA.gz_read_exit_walkA;exact (conj merged (conj free' (conj valid' (conj geo foot))))|].
    intros ms (-> & restored). exists mf. split;[reflexivity|]. exact (conj writes (conj wm (conj valid' restored))).
Qed.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Walk Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AImg F_errno_location.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShzBandSA ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchGuardA GzipFetchFileStartA GzipFetchFileA
  GzipReadFileEntryA GzipReadFrameA GzRdOpsNrLeafPfA GzipReadSmallCopyA GzipReadFetchA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module Start := GzipFetchFileStartA.
Module N := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).
Local Notation errno := GzCallInstSA.gzc_errno_addrA.

Definition first_memory p out top q E m mf saved j :=
  rw_cells psegsAS mf q (Start.slots p j++saved) /\ rw_cells psegsAS mf (p+8) [C8 (wz out)] /\
  rw_cells psegsAS mf (p+76) [C4 (wz 0)] /\ rw_cells psegsAS mf E [C4 (wz 0)] /\
  rw_cells psegsAS mf p [C4 (wz 0)] /\
  munch [(q,top);(p+8,p+16);(p+76,p+80);(p,p+4);(E,E+4)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf.

Definition first_post_at (at_head:bool) p out sz fd top gp tp t0 t1 t2 t3 t4 t5 t6 fr fc m saved (ms:machine_state) :=
  let q:=top + -208 in let E:=errno tp in
  exists j b3 b4 b5 b6 b7 mf,
    (if at_head then exists b0 b1 b2,
       ms=GzipFetchFileA.load_state (AddrAS.f_gz_fetch+760) p out (2*sz) (wz (AddrAS.f_gz_fetch+700))
         (wz q) gp tp t0 t1 t2 E b0 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 fr fc mf
     else ms=GzipFetchFileA.load_state AddrAS.f_tramp_sys_read p out (2*sz) (wz (AddrAS.f_gz_fetch+808))
       (wz q) gp tp t0 t1 t2 E (wz fd) (wz out) (wz (Z.min (2*sz) (2^30))) b3 b4 b5 b6 b7 t3 t4 t5 t6 fr fc mf) /\
    first_memory p out top q E m mf saved j.

Definition first_post := first_post_at false.

 
Theorem first_at at_head p out sz err retry fd ev ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc m R top lo oldnext oldhave :
  let q:=top + -208 in let E:=errno tp in let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAS m -> N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top ->
  mem_inv psegsAS m -> stk psegsAS m lo top -> (p+248<=q \/ top<=p) ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> rw_cells psegsAS m (p+76) [C4 (wz retry)] ->
  -2^31<=err<2^31 -> (err=0 \/ err= -5 \/ retry<>0) -> -2^31<=retry<2^31 ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] -> rw_cells psegsAS m (p+40) [C4 (wz sz)] -> 0<2*sz<2^31 ->
  rw_cells psegsAS m (p+56) [C8 (wz out)] -> rw_cells psegsAS m (p+8) [C8 oldnext] ->
  rw_cells psegsAS m E [C4 (wz ev)] -> GzipReadFileEntryA.grd_errnoA p E m R (top+64) ->
  rw_cells psegsAS m p [C4 oldhave] -> rw_cells psegsAS m (p+28) [C4 (wz fd)] -> -2^31<=fd<2^31 ->
  evtF psegsAS R (first_post_at at_head p out sz fd top gp tp t0 t1 t2 t3 t4 t5 t6 fr fc m saved)
   (MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  intros q E saved block fp base geo foot valid free apart error again er allowed ar how size width outptr next errcell
     errno_geo have fdcell fd32.
  assert (above:0<=p) by (pose proof block as (_ & _ & bounds);unfold amem_rng,HIGHMEM_LO in bounds;lia).
  eapply evtF_cut;[eapply GzipFetchGuardA.enter;first [eassumption|unfold q in apart;lia]|].
  intros ms (junk & m1 & -> & frame1 & write1 & wm1 & mi1 & stk1 & block1). fold q in frame1,stk1.
  assert (keep1:forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 -> rw_cells psegsAS m a cs ->
      rw_cells psegsAS m1 a cs).
  { intros a cs l h own. eapply rw_cells_transport;[exact own|exact write1|exact wm1|].
    clear -apart l h;cbn [disjoint_from];unfold q in *;intuition lia. }
  eapply evtF_cut;[eapply Start.allowed;first [eassumption|exact (proj1 foot)|eapply keep1;[lia|cbn;lia|exact again]]|].
  intros ms (g0 & g1 & ->). eapply evtF_cut.
  - eapply Start.prepare;first [eassumption|lia|eapply keep1;[lia|cbn;lia|eassumption]].
  - intros ms (j & b2 & b3 & b4 & b5 & b6 & b7 & m2 & -> & frame2 & next2 & again2 & write2 & wm2 & mi2).
    fold q in frame2,write2. fold saved in frame2.
    assert (W:munch [(q,top);(p+8,p+16);(p+76,p+80)] m m2).
    { eapply munch_trans;[eapply munch_weaken;[|exact write1]|exact write2].
      intros x away;clear -away;cbn [outside] in *;unfold q in *;intuition lia. }
    pose proof (wmono_trans _ _ _ _ wm1 wm2) as WM.
    pose proof geo as (room & aligned & high & floor & img). fold q in floor.
    pose proof block as (_ & _ & bounds).
    destruct errno_geo as (esh & ealg & ebounds & eframe & ehandle & efoot & esfoot).
    assert (errno_sep:E+4<=q \/ top<=E) by (clear -eframe;unfold q;lia).
    assert (regions:ASpKitSA.win_amem [(q,top);(p+8,p+16);(p+76,p+80)]).
    { clear -bounds floor high. constructor;[cbn [fst snd];right;unfold q in *;lia|].
      constructor;[cbn [fst snd];unfold amem_rng in *;intuition lia|].
      constructor;[cbn [fst snd];unfold amem_rng in *;intuition lia|constructor]. }
    assert (block2:gz_blkA m2 p).
    { eapply gz_blkA_munch;[exact above| |exact block|exact W]. intros x band;clear -band bounds floor;cbn [outside];unfold amem_rng,q in *;intuition lia. }
    assert (esh2:shz psegsAS m2 E 4) by (eapply ShzBandSA.shz_munch_bandSA;[exact esh|exact W|exact regions|
      unfold amem_rng,HIGHMEM_LO in ebounds;lia|lia|unfold amem_rng,SHB in ebounds;lia]).
    assert (e2:rw_cells psegsAS m2 E [C4 (wz ev)]) by (eapply rw_cells_transport;[exact errcell|exact W|exact WM|
      clear -apart ehandle errno_sep;cbn [disjoint_from cells_size csize];intuition lia]).
    assert (h2:rw_cells psegsAS m2 p [C4 oldhave]) by (eapply rw_cells_transport;[exact have|exact W|exact WM|
      clear -apart ehandle errno_sep;cbn [disjoint_from cells_size csize];intuition lia]).
    eapply evtF_cut;[unfold Start.errno_state;eapply F_errno_location.errno_location_spec;exact (proj1 foot)|].
    intros ms ->. change AImg.asegs with psegsAS.
    rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
    eapply evtF_cut;[eapply Start.resume with (E:=E);first [eassumption|
      exact (conj esh2 (conj ealg (conj ebounds (conj eframe (conj ehandle (conj efoot esfoot))))))]|].
    intros ms (x0 & x1 & mf & -> & err3 & have3 & write3 & wm3 & mi3).
    assert (changes:munch [(q,top);(p+8,p+16);(p+76,p+80);(p,p+4);(E,E+4)] m mf).
    { eapply munch_trans; eapply munch_weaken;[|exact W| |exact write3];intros x away;clear -away;cbn [outside] in *;tauto. }
    pose proof (wmono_trans _ _ _ _ WM wm3) as mono.
    assert (fd3:rw_cells psegsAS mf (p+28) [C4 (wz fd)]) by (eapply rw_cells_transport;[exact fdcell|exact changes|exact mono|
      clear -apart ehandle errno_sep;cbn [disjoint_from cells_size csize];intuition lia]).
    assert (block3:gz_blkA mf p).
    { eapply gz_blkA_munch;[exact above| |exact block2|exact write3]. intros x band;clear -band bounds ebounds;cbn [outside];unfold amem_rng in *;intuition lia. }
    assert (post_mem:first_memory p out top q E m mf saved j).
    { unfold first_memory.
      split;[eapply rw_cells_transport;[exact frame2|exact write3|exact wm3|clear -apart errno_sep;change (disjoint_from [(E,E+4);(p,p+4)] q 208);unfold q in *;cbn [disjoint_from];intuition lia]|].
      split;[eapply rw_cells_transport;[exact next2|exact write3|exact wm3|clear -ehandle;cbn [disjoint_from cells_size csize];intuition lia]|].
      split;[eapply rw_cells_transport;[exact again2|exact write3|exact wm3|clear -ehandle;cbn [disjoint_from cells_size csize];intuition lia]|].
      exact (conj err3 (conj have3 (conj changes (conj mono mi3)))). }
    destruct at_head.
    + apply evtF_done. exists j,b3,b4,b5,b6,b7,mf. split;[exists x0,x1,b2;reflexivity|exact post_mem].
    + eapply evtF_mono;[eapply GzipFetchFileA.read_call with (got:=0);first [eassumption|exact (proj1 foot)|lia]|].
      intros ms ->. rewrite Z.add_0_r,Z.sub_0_r. exists j,b3,b4,b5,b6,b7,mf. split;[reflexivity|exact post_mem].
Qed.
Definition first := first_at false.

Definition saved p len dest total := F.grd_savedA (wz (p+28)) (wz SHB) (wz 0) total
  (wz (p+16)) (wz (shadow_of p)) (wz len) (wz len) dest (wz len) (wz 4294967295) (wz p) (wz (AddrAS.f_gz_read+1176)).

 
Theorem from_loop_at at_head p out len sz err retry fd ev dest r2 r4 total r9 link gp tp t0 t1 t2
   a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m R SP lo j0 j8 j56 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 oldnext :
  let frame:=F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let top:=SP + -272 in let q:=top + -208 in let E:=errno tp in
  F.grd_st_preA p m R SP lo frame -> shbase_ok psegsAS m ->
  N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top -> (p+248<=q \/ top<=p) ->
  0<len<2*sz -> 2*sz<2^31 -> rw_cells psegsAS m p [C4 (wz 0)] ->
  (rw_cells psegsAS m (p+88) [C4 (wz 0)] \/ exists ef ain,
    rw_cells psegsAS m (p+88) [C4 (wz ef)] /\ -2^31<=ef<2^31 /\ ef<>0 /\
    rw_cells psegsAS m (p+144) [C4 (wz ain)] /\ 0<ain<2^31) ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] -> rw_cells psegsAS m (p+40) [C4 (wz sz)] ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> rw_cells psegsAS m (p+76) [C4 (wz retry)] ->
  -2^31<=err<2^31 -> (err=0 \/ err= -5 \/ retry<>0) -> -2^31<=retry<2^31 ->
  rw_cells psegsAS m (p+56) [C8 (wz out)] -> rw_cells psegsAS m (p+8) [C8 oldnext] ->
  rw_cells psegsAS m E [C4 (wz ev)] -> GzipReadFileEntryA.grd_errnoA p E m R (top+64) ->
  rw_cells psegsAS m (p+28) [C4 (wz fd)] -> -2^31<=fd<2^31 ->
  evtF psegsAS R (first_post_at at_head p out sz fd top gp tp t0 t1 t2 t3 t4 t5 t6 fr fc m
    (saved p len dest total))
   (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 dest r4 (wz len) total r9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
        t3 t4 t5 t6 fr fc m SP).
Proof.
  intros frame top q E ready base innergeo innerfp apart small capacity have readable how size error again er
    permit rr outptr next errno_cell errno_geo fdcell fd32.
  pose proof ready as (block & (_ & free & valid & _) & _ & fp).
  eapply evtF_cut;[eapply GzipReadSmallCopyA.call with (sz:=sz);first [eassumption|lia]|].
  intros ms (b1 & ->). unfold F.grd_ms2A,F.grd_ms0A.
  eapply first_at;first [eassumption|lia].
Qed.
Definition from_loop := from_loop_at false.

 
Lemma resume_with result p out len dest total link gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R SP lo junk :
  let top:=SP + -272 in let q:=top + -208 in let back:=wz (AddrAS.f_gz_read+1176) in
  N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top ->
  mem_inv psegsAS m -> stk psegsAS m lo q ->
  rw_cells psegsAS m q (Start.slots p junk ++ saved p len dest total) ->
  evtF psegsAS R (fun ms=>
    ms=F.grd_ms2A (AddrAS.f_gz_read+1176) p (wz len) dest (wz len) (wz len) total (wz 0) back gp tp t0 t1 t2
      (wz result) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP /\ stk psegsAS m lo top)
    (GzipFetchFileA.load_state (AddrAS.f_gz_fetch+1008) p out result link (wz q) gp tp t0 t1 t2 E
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top q back geo foot valid free slots.
  destruct (Start.merge_slots _ _ _ _ _ slots) as (j & merged). unfold saved in merged.
  eapply evtF_mono;[eapply GzipFetchFileA.leave_with with (result:=result);first [eassumption]|].
  intros ms (-> & restored). unfold back.
  rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
  exact (conj eq_refl restored).
Qed.

 
Lemma resume_read p out len dest total link gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R SP lo junk :
  let top:=SP + -272 in let q:=top + -208 in let back:=wz (AddrAS.f_gz_read+1176) in
  0<len<2^31 -> N.nrl_geoA 208 top lo -> N.nrl_fpA R 208 top -> N.nrl_fpA R 272 SP ->
  mem_inv psegsAS m -> stk psegsAS m lo q ->
  rw_cells psegsAS m q (Start.slots p junk ++ saved p len dest total) ->
  evtF psegsAS R (fun ms=>
    ms=F.grd_ms2A (AddrAS.f_gz_read+848) p (wz len) dest (wz len) (wz len) total (wz 0) back gp tp t0 t1 t2
       (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP /\ stk psegsAS m lo top)
    (GzipFetchFileA.load_state (AddrAS.f_gz_fetch+1008) p out 0 link (wz q) gp tp t0 t1 t2 E
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top q back width geo foot outer valid free saved.
  eapply evtF_cut;[eapply (resume_with 0);first [eassumption]|].
  intros ms (-> & restored).
  eapply evtF_mono;[eapply GzipReadFetchA.gz_read_fetch_ret_ok_walkA with (p:=p)(SP:=SP)(a0:=wz 0);eassumption|].
  intros ms ->. exact (conj eq_refl restored).
Qed.

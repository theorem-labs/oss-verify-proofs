(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateBlkA GzReadM GzipAvailBytes GzipAvailModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzRepsCAU GzLeafStateAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailPrepareAU GzipAvailRunAU GzipAvailSuccessAU
  GzipAvailEffectAU GzipAvailFinishAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module I:=GzipAvailInputAU. Module M:=GzipAvailMoveAU. Module P:=GzipAvailPrepareAU.
Module K:=GzipAvailFinishAU. Module X:=GzipAvailEffectAU. Module Call:=GzipAvailRunAU. Module Return:=GzipAvailSuccessAU.
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation depth:=TrampSysStmt2SAU.READ_DEPTH_A.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation tbl d lib := (bmapA (DState.d_blocks d) lib).
Section Refill.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition outcome_flag (again:bool) D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc r got sy er ms :=
  let table:=tbl d lib in let top:=bv_unsigned sp in let ai:=gz_avail_in g in let cap:=gz_size g in
  let mf:=ms_mem ms in
    K.returned ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc mf ms /\
    F.post D sp tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA table p g a \/ False) lo m st (F.state d sy er) mf lib fc B R /\
    weak mf tp /\ (strong m tp->strong mf tp) /\
    exists bi ii obj self nin off bs,let base:=ab3_addr obj in let moved:=M.compact bs ai off in
      I.input m table p g bi ii obj nin off bs /\ P.blocks table lib p g bi obj self /\
      K.written mf p base (ai+count got) (if r=?0 then 1 else 0) /\ rw_cells psegsAUS mf (p+76) [C4 (wz (if again then 1 else 0))] /\
      rw_cells psegsAUS mf base [CB (length bs) (GzipAvailBytes.replace_bytes moved (Z.to_nat ai) got)] /\
      shz psegsAUS mf base cap /\ gz_blkA mf p /\
      munch (X.writes (top-D) top p base cap tp) m mf /\ wmono psegsAUS m mf.

Definition outcome := outcome_flag false.
Theorem cases D T L R m st d lb lib fk p g lo B
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (f:bvmap 5 word) (fc:bv 32) r got sy er :
  let table:=tbl d lib in let top:=bv_unsigned sp in let ai:=gz_avail_in g in let cap:=gz_size g in let n:=cap-ai in
  208+depth<=D -> bv_unsigned a0=p -> 0<cap -> (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp -> rep m table p g ->
  GzStateBlkA.gz_in_heapA table g (lb++lib) -> GzReadM.gz_rhinv g ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,got,sy,er) -> GzipAvailModel.accepted r er got ->
  evtF psegsAUS R (outcome_flag (r<?0) D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc r got sy er)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      f (wz AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros table top ai cap n deep addr size err eof call pin handle owned read model positive.
  change depth with 4144 in deep. destruct (GzReadM.gz_rhinv_want g read) as (_ & limit).
  eapply evtF_cut;[eapply (P.call resv D T L R m st d lb lib fk p g lo B);first [assumption|lia]|].
  intros join (bi & ii & obj & self & nin & off & bs & (u0 & u1 & u2 & u3 & joined) & input & blocks &
    after & pinned & strong_keep & fields & cover & data & len & prefix & shadow & moved_mu & moved_wm).
  set (mj:=ms_mem join) in *. set (moved:=M.compact bs ai off) in *.
  fold table in input,blocks. pose proof input as [model_in hit ilen fits counts interval cursor original oldlen live [clean app] fd32 _ _ _].
  fold ai cap in counts,oldlen,fits. fold cap in limit,size. fold ai in moved. fold moved in data,len,prefix. fold cap in app.
  assert (length:count moved=cap) by (rewrite len;exact oldlen). rewrite <-len in data,shadow.
  assert (eval:GzLoadKitP.load_run (S (Z.to_nat (count moved-ai))) (gz_fd g) (count moved-ai) [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,got,sy,er))
    by (rewrite length;exact model).
  eapply evtF_cut.
  { eapply (Call.call resv D T L R st d lb lib fk ra sp gp tp u0 u1 u2
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 t4 t5 t6 f fc lo B p g table bi obj self nin moved join r got sy er).
    all:first [exact after|exact pinned|exact joined|exact blocks|exact fields|exact cover|exact data|exact shadow|exact eval|exact fd32|
      solve [rewrite length;exact app]|change depth with 4144;lia|lia]. }
  intros last (m1 & j & exit & saved & callee & fld & pre1 & p0 & keep1 & setup & wsetup).
  eapply evtF_mono.
  { eapply (Return.cases resv D T L R st d lb lib fk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc lo B p g
     table bi obj self nin moved last m1 j r got sy er).
    all:first [exact positive|exact blocks|exact cover|exact pre1|exact p0|exact saved|exact callee| exact fld|exact exit|
      solve [rewrite length;exact app]|change depth with 4144;lia|lia]. }
  intros ms (returned & written & retry & finalpre & finalpin & preserve & bytes & newshadow & gz & lastwrites & finalmono).
  set (mf:=ms_mem ms) in *. fold top ai cap in lastwrites,setup,moved_mu,bytes,newshadow,written. set (base:=ab3_addr obj) in *.
  assert (spans:munch (X.writes (top-D) top p base cap tp) m mf).
  { eapply munch_trans;[eapply munch_weaken;[|exact moved_mu]|eapply munch_trans;[eapply munch_weaken;[|exact setup]|eapply munch_weaken;[|exact lastwrites]]].
    all:destruct (r<?0);intros x away;unfold X.writes,K.terminal_stores,K.stores,F.writes in *;cbn [outside List.app] in *;change depth with 4144 in *;
        try rewrite length;intuition lia. }
  assert (mono:wmono psegsAUS m mf) by (eapply wmono_trans;[exact moved_wm|eapply wmono_trans;eassumption]).
  unfold outcome_flag;cbv zeta;fold table top ai cap mf.
  split;[exact returned|]. split;[exact (X.restore resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g bi obj self cap sy er
     call blocks hit ltac:(lia) finalpre spans mono)|]. split;[exact finalpin|]. split;[intuition|].
  exists bi,ii,obj,self,nin,off,bs. cbv zeta. fold base moved. split;[exact input|]. split;[exact blocks|]. split;[exact written|]. split;[exact retry|].
  split;[now rewrite <-len|]. split;[now rewrite <-length|]. exact (conj gz (conj spans mono)).
Qed.
Theorem call D T L R m st d lb lib fk p g lo B
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (f:bvmap 5 word) (fc:bv 32) r got sy er :
  let table:=tbl d lib in let top:=bv_unsigned sp in let ai:=gz_avail_in g in let cap:=gz_size g in let n:=cap-ai in
  208+depth<=D -> bv_unsigned a0=p -> 0<cap -> (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp -> rep m table p g ->
  GzStateBlkA.gz_in_heapA table g (lb++lib) -> GzReadM.gz_rhinv g ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,got,sy,er) -> 0<=r ->
  evtF psegsAUS R (outcome D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc r got sy er)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      f (wz AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros table top ai cap n deep addr size errors eof pre pin represented owned read ran nonneg.
  pose proof (cases D T L R m st d lb lib fk p g lo B ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
     s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc r got sy er deep addr size errors eof pre pin represented owned read ran (or_introl nonneg)) as event.
  rewrite (proj2 (Z.ltb_ge r 0) nonneg) in event;exact event.
Qed.
End Refill.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadLoopHeadAU GzipBulkReadFrameAU GzipBulkReadModeAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipBulkReadFrameAU. Module Head:=GzipReadLoopHeadAU. Module Mode:=GzipBulkReadModeAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation pc n:=(wz (AddrAUS.f_gz_read+n)).
Definition target have eof avail how n sz :=
  if have=?0 then
    if (eof=?0) || negb (avail=?0) then Mode.target how n sz else 996
  else 408.
Lemma run p have eof avail how sz got n top lo old R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6 fr fc :
  let q:=top-240 in let off:=target have eof avail how n sz in
  0<n<=32768 -> 0<=have<2^31 -> -2^31<=eof<2^31 -> 0<=avail<2^31 -> 0<=sz<=65536 ->
  (how=0 \/ how=1 \/ how=2) -> p+248<=lo -> gz_blkA m p -> gz_fpA R p -> nrl_geoA 240 top lo -> nrl_fpA R 240 top ->
  F.locals q p m -> rw_cells img m (q+132) [C4 old] -> rw_cells img m p [C4 (wz have)] ->
  rw_cells img m (p+88) [C4 (wz eof)] -> rw_cells img m (p+144) [C4 (wz avail)] ->
  rw_cells img m (p+72) [C4 (wz how)] -> rw_cells img m (p+40) [C4 (wz sz)] -> mem_inv img m -> stk img m lo q ->
  evtF img R (fun last=>exists mf b1 b2 b3,
    last=MS (F.registers ra (wz q) gp tp t0 t1 t2 p got n (wz n) b1 b2 b3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc off) fc None mf (seg_rom img) /\
    (off=408 -> b1=wz have) /\ (off=744 \/ off=784 -> b2=wz n) /\ F.locals q p mf /\
    rw_cells img mf (q+132) [C4 (wz n)] /\ munch [(q+132,q+136)] m mf /\ wmono img m mf /\ mem_inv img mf /\ stk img mf lo q)
    (MS (F.registers ra (wz q) gp tp t0 t1 t2 p got n a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 376) fc None m (seg_rom img)).
Proof.
  intros q off len hv ef av size modes apart blk footprint geo covered slots amount hcell ecell acell modecell sizecell mi stack.
  eapply evtF_cut;[eapply (Head.pending p got n have top lo old R m);eassumption|].
  intros ms (mf & -> & count & writes & mono & valid & stack1).
  pose proof (proj1 geo) as floor.
  assert (slots1:F.locals q p mf).
  { eapply rw_cells_transport;[exact slots|exact writes|exact mono|]. cbn [F.fixed disjoint_from cells_size csize];intuition lia. }
  unfold off,target. destruct (have=?0) eqn:empty.
  2:{ apply evtF_done;do 4 eexists;split;[reflexivity|].
      split;[easy|]. split;[intros [bad|bad];discriminate|].
      exact (conj slots1 (conj count (conj writes (conj mono (conj valid stack1))))). }
  assert (blk1:gz_blkA mf p).
  { pose proof blk as (_ & _ & band). eapply (gz_blkA_munch [(q+132,q+136)] m mf p);[unfold amem_rng,HIGHMEM_LO in band;lia| |exact blk|exact writes].
    intros x xrange;pose proof geo as (_ & _ & _ & level & _);cbn [outside];unfold q in *;lia. }
  eapply evtF_cut;[eapply (Head.empty p got n eof avail top lo R mf);first [eassumption|eapply rw_cells_transport;[eassumption|exact writes|exact mono|cbn [disjoint_from cells_size csize];unfold q in *;intuition lia]]|].
  intros ms (b1 & ->). unfold Head.available.
  destruct ((eof=?0) || negb (avail=?0))%bool.
  2:{ apply evtF_done;do 4 eexists;split;[reflexivity|]. split;[congruence|]. split;[intuition congruence|].
      exact (conj slots1 (conj count (conj writes (conj mono (conj valid stack1))))). }
  eapply evtF_mono;[eapply (Mode.select p n got n how sz top lo R mf);first [eassumption|eapply rw_cells_transport;[eassumption|exact writes|exact mono|cbn [disjoint_from cells_size csize];unfold q in *;intuition lia]]|].
  intros last (b1' & b2 & b3 & -> & a2next). do 4 eexists;split;[reflexivity|]. split.
  - unfold Mode.target. destruct ((how=?0) || (n<?2*sz))%bool, (how=?1);congruence.
  - split;[intros [direct|direct];apply a2next;lia|]. exact (conj slots1 (conj count (conj writes (conj mono (conj valid stack1))))).
Qed.

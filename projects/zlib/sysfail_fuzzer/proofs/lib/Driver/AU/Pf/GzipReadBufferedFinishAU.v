(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Walk Arr Frame Tac RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadFrameAU GzipReadBufferedTransferAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Module W:=GzipReadBufferedTransferAU. Module F:=GzipBulkReadFrameAU. Module N:=GzRdOpsNrLeafPfAU.
Local Notation pc off:=(wz (AddrAUS.f_gz_read+off)).
Local Notation regs ra sp gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 dest t3 t4 t5 t6 :=
  (F.registers ra sp gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of (p+8))) (wz dest) t3 t4 t5 t6).

Definition writes p:list (Z*Z):=[(p,p+4);(p+8,p+24)].

Lemma finish p dest cursor have pos err got remain n top lo R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let q:=top-240 in 0<n<=have -> have<2^31 -> n<=remain<=32768 -> 0<cursor -> cursor+n<2^64 ->
  0<dest -> dest+n<2^64 -> -2^31<=err<2^31 -> -2^63<=pos -> pos+n<2^63 -> p+248<=lo ->
  gz_blkA m p -> gz_fpA R p -> N.nrl_geoA 240 top lo -> N.nrl_fpA R 240 top ->
  rw_cells image m (q+132) [C4 (wz n)] -> rw_cells image m (p+8) [C8 (wz cursor)] ->
  rw_cells image m p [C4 (wz have)] -> rw_cells image m (p+120) [C4 (wz err)] -> rw_cells image m (p+16) [C8 (wz pos)] ->
  mem_inv image m -> stk image m lo q ->
  evtF image R (fun ms=>exists b3 b4 b5 b6 mf,
    ms=MS (regs ra (wz q) gp tp t0 t1 t2 p (got+n) (remain-n) (wz (W.status err)) (wz (dest+n)) (wz n)
      b3 b4 b5 b6 a7 (W.destination dest remain n) t3 t4 t5 t6) fr (pc (W.next remain n err)) fc None mf (seg_rom image) /\
    rw_cells image mf p [C4 (wz (have-n))] /\ rw_cells image mf (p+8) [C8 (wz (cursor+n))] /\
    rw_cells image mf (p+16) [C8 (wz (pos+n))] /\ munch (writes p) m mf /\
    wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (regs ra (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 dest t3 t4 t5 t6)
      fr (pc 452) fc None m (seg_rom image)).
Proof.
  intros q size width limit cur cc dst dc signed minimum maximum floor block footprint geo cover amount ptr hv er poscell valid stack.
  eapply evtF_cut;[exact (W.fields p dest cursor have err got remain n top lo R m ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc size width cur cc signed floor block footprint geo cover amount ptr hv er valid stack)|].
  intros ms (u1 & u2 & u3 & mid & -> & ptr1 & hv1 & changes & wm & mi & short).
  eapply evtF_cut;[eapply W.status_word;[exact signed|exact (proj1 cover)]|]. intros ms ->.
  pose proof block as (_ & _ & app).
  assert (block1:gz_blkA mid p).
  { eapply gz_blkA_munch;[| |exact block|exact changes].
    - unfold amem_rng,HIGHMEM_LO in app;lia.
    - intros x shadow. cbn [outside fst snd]. unfold amem_rng in app;intuition lia. }
  assert (spill:rw_cells image mid (q+132) [C4 (wz n)]).
  { eapply rw_cells_transport;[exact amount|exact changes|exact wm|]. pose proof (proj1 geo);unfold q;cbn [disjoint_from fst snd cells_size csize];intuition lia. }
  assert (position:rw_cells image mid (p+16) [C8 (wz pos)]).
  { eapply rw_cells_transport;[exact poscell|exact changes|exact wm|]. cbn [disjoint_from fst snd cells_size csize];intuition lia. }
  eapply evtF_mono;[exact (W.advance p dest pos err got remain n top lo R mid ra gp tp t0 t1 t2 u1 u2 u3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
      ltac:(lia) ltac:(lia) dst dc minimum maximum floor block1 footprint geo cover spill position mi short)|].
  intros ms (v3 & v4 & v5 & v6 & mf & -> & ps & effects & writable & final_mi & final_stack).
  exists v3,v4,v5,v6,mf. split;[reflexivity|].
  split;[eapply rw_cells_transport;[exact hv1|exact effects|exact writable|cbn [disjoint_from fst snd cells_size csize];intuition lia]|].
  split;[eapply rw_cells_transport;[exact ptr1|exact effects|exact writable|cbn [disjoint_from fst snd cells_size csize];intuition lia]|].
  split;[exact ps|]. split;[|exact (conj (wmono_trans _ _ _ _ wm writable) (conj final_mi final_stack))].
  eapply munch_trans; eapply munch_weaken;[|exact changes| |exact effects];intros x away;unfold writes in away;cbn [outside fst snd] in *;intuition lia.
Qed.

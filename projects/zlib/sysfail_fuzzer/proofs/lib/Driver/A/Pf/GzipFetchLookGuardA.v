(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchGuardA GzipFetchFileStartA.

Lemma enter ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc m p sp lo R err retry :
  gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAS m ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> -2^31<=err<2^31 ->
  rw_cells psegsAS m (p+76) [C4 (wz retry)] -> -2^31<=retry<2^31 ->
  (err=0 \/ err= -5 \/ retry<>0) -> mem_inv psegsAS m -> stk psegsAS m lo sp ->
  nrl_geoA 208 sp lo -> nrl_fpA R 208 sp -> (p+248<=sp-208 \/ sp<=p) ->
  evtF psegsAS R (fun ms=>exists junk mf b0 b1 b2,
     ms=MS (mkR ra (wz (sp + -208)) gp tp t0 t1 t2 (wz p) s1 b0 b1 b2 a3 a4 a5 a6 a7
         s2 (wz SHB) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz (AddrAS.f_gz_fetch+136)) fc None mf (seg_rom psegsAS) /\
     rw_cells psegsAS mf (sp + -208) (CB 104 junk :: grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
     munch [(sp-208,sp)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo (sp + -208) /\ gz_blkA mf p)
   (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  intros block fp base error er again rr pass valid stack geo cover apart.
  eapply evtF_cut.
  - eapply GzipFetchGuardA.enter;eassumption.
  - intros mid (j & mf & -> & saved & writes & wm & inv & stk1 & h).
    assert (retry1:rw_cells psegsAS mf (p+76) [C4 (wz retry)]).
    { eapply rw_cells_transport;[exact again|exact writes|exact wm|cbn [disjoint_from cells_size csize];lia]. }
    eapply evtF_mono;[eapply GzipFetchFileStartA.allowed;[exact h|exact fp|exact (proj1 cover)|exact er|exact pass|exact rr|exact retry1]|].
    intros last (b0 & b1 & ->). exists j,mf,b0,b1,a2;split;[reflexivity|].
    exact (conj saved (conj writes (conj wm (conj inv (conj stk1 h))))).
Qed.

(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderObjectsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
Import -(notations) DslZlib DslZlibS.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation ablk3 := (aptrA*Z*Z)%type.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderRangesA HeaderCellsA.
#[local] Abbreviation obuf_of := (fun (ok:bool) (n:N)=>if ok then Some (repeatN n 0) else None).
#[local] Abbreviation cap_of := (fun (ok:bool) (n:N)=>if ok then Z.of_N n else 0).
Definition header (e n c:bool) (em nm cm:N) := mkGZH 0 0 0 0 (obuf_of e em) 0 (cap_of e em)
   (obuf_of n nm) (cap_of n nm) (obuf_of c cm) (cap_of c cm) 0 0.
Section Register.
Context {rc:runConstT}.
Lemma from_blocks : forall F RNG LA2 LBL ps (d:DS) s m pre (p:aptrA) A
 (eok nok cok:bool) (em nm cm:N) (exa nma cma:Z),
 AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F (pre++LA2) LBL) m ->
 LR m d ps LA2 LBL -> actx_siteA F ->
    a8A_bufsA pre (p, A, 96) m (obuf_of eok em) (obuf_of nok nm) (obuf_of cok cm) exa nma cma ->
    rw_cells psegsAUS m (A + 16) (h18A_hcells exa (cap_of eok em) nma (cap_of nok nm) cma (cap_of cok cm)) ->
    0 <= cap_of eok em <= 256 -> 0 <= cap_of nok nm <= 256 -> 0 <= cap_of cok cm <= 256 ->
    let hid := zt_next_hid (d_t d) in
    let gh := header eok nok cok em nm cm in
    exists HA', HA' hid = Some (A + 16) /\ 0 < hid
      /\ ZtRepA.obuf_ptrA HA' (ZtRepA.hkeyA hid 1) (obuf_of eok em) exa
      /\ ZtRepA.obuf_ptrA HA' (ZtRepA.hkeyA hid 2) (obuf_of nok nm) nma
      /\ ZtRepA.obuf_ptrA HA' (ZtRepA.hkeyA hid 3) (obuf_of cok cm) cma
      /\ LibRepFullA.librepFullAH HA' m (sd_t d (snd (zt_new_head (d_t d) gh))) ps (pre++LA2) LBL
      /\ zt_heads (snd (zt_new_head (d_t d) gh)) = zt_heads (d_t d) ++ [(hid, gh)]
      /\ ~ In hid (map fst (zt_heads (d_t d))) /\ ~ In hid (map fst (zt_ibufs (d_t d))).
Proof.
 intros F R base lb ps d s m pre p A e n co em nm cm exa nma cma heap rep site buffers cells emax nmax cmax.
 eapply (HeaderObjectsA.from_blocks F R base lb ps d s m pre p A (header e n co em nm cm) exa nma cma);
  [exact heap|exact rep|exact site|exact buffers|].
 intros HA lo align top ex_ptr name_ptr comment_ptr. unfold header.
 eapply gzh_cellsA_H18;first [exact cells|exact lo|exact align|exact top|exact ex_ptr|exact name_ptr|exact comment_ptr|lia].
Qed.
End Register.

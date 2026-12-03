(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Image Cells Frame RunConst Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA AcquireMemoryA AcquireCloseA ArmKeepKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
Import ListNotations.
Local Open Scope Z_scope.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireMemoryA.
Module L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
#[local] Abbreviation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
#[local] Abbreviation hook := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_XA.

Section Library.
Context {rc:runConstT}.
Lemma member F la lbl extra b :
 (In b la \/ In b lbl) -> In (to_ablock b) (M.LBa F la (extra++lbl)).
Proof. intro h. apply M.In_LBa_l. repeat rewrite in_app_iff;tauto. Qed.

Lemma stable {rep hp} (laws:L.lib_lawsA rep hp) F R R' d ps la lbl old new st st' m m' sp :
 rep m d ps la lbl -> M.arena_blocks_ofA d la ->
 H.AHEAP AI (ac_L F) R st (M.LBa F la (old++lbl)) m ->
 H.AHEAP AI (ac_L F) R' st' (M.LBa F la (new++lbl)) m' ->
 C.callpresA AI (M.LBa F la (old++lbl)) sp (fun _=>False) m m' ->
 rep m' d ps la lbl.
Proof.
 intros before arena heap heap' keep.
 assert (image:exists iv, In iv (H.aci AI) /\ fst iv<=A_DSLC_LO /\ A_DSLC_HI<=snd iv).
 { rewrite AInstanceFSAU.AI_SA_aci;apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GlobalShadowAU.covb_ok;vm_compute;reflexivity. }
 assert (data:forall b a,In b la \/ In b lbl -> ab3_addr b<=a<ab3_addr b+ab3_size b -> 0<=a<2^64 ->
    m' (wa a)=m (wa a) /\ (wview psegsAUS m (wa a)<>None -> wview psegsAUS m' (wa a)<>None)).
 { intros [[p base] n] a here range valid. change (base<=a<base+n) in range.
   pose proof (member F la lbl old _ here) as inheap.
   pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap inheap) as (low & _).
   change (Blocks.AIMG_HI<=base) in low.
   refine (keep _ valid _ _).
   - right;right;left;exists (to_ablock (p,base,n));split;assumption.
   - intros [no|[counter|armed]];[exact no| |].
     + assert (PAEF_BLOCK+12<=Blocks.AIMG_HI) by (vm_compute;discriminate);lia.
     + assert (AddrAUS.d_fa_n+4<=Blocks.AIMG_HI) by (vm_compute;discriminate);lia. }
 apply (L.ll_frame_sA rep hp laws m m' d ps la lbl before);[|exact arena].
 intros a valid [(b & here & range)|[(b & here & range)|[first|[second|(a' & b & ->)]]]].
 - exact (data b a (or_intror here) range valid).
 - exact (data b a (or_introl (M.In_lib_arenaA _ _ here)) range valid).
 - destruct image as (iv & inside & lower & upper). apply keep;[exact valid|right;left;exists iv;split;[exact inside|]|].
   + assert (A_DSLC_LO<=AddrAUS.d_fa_ready) by (vm_compute;discriminate).
     assert (AddrAUS.d_sc_win+32<=A_DSLC_HI) by (vm_compute;discriminate);lia.
   + intros [no|hit];[exact no|revert hit;OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireCloseA.off_hook first].
 - destruct image as (iv & inside & lower & upper). apply keep;[exact valid|right;left;exists iv;split;[exact inside|]|].
   + assert (A_DSLC_LO<=AddrAUS.d_dsl_alloc_armed) by (vm_compute;discriminate).
     assert (AddrAUS.d_dsl_alloc_armed+32<=A_DSLC_HI) by (vm_compute;discriminate);lia.
   + intros [no|hit];[exact no|revert hit;OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AcquireCloseA.off_hook second].
 - assert (hb:exists b, (In b la \/ In b lbl) /\ ab3_addr b<=a'<ab3_addr b+ab3_size b).
   { destruct b as [(b & here & range)|(b & here & range)].
     - exists b;exact (conj (or_intror here) range).
     - exists b;exact (conj (or_introl (M.In_lib_arenaA _ _ here)) range). }
   destruct hb as ([[p base] n] & here & range).
   pose proof (ArmKeepKitSAU.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p base n a'
     heap (member F la lbl old _ here) heap' (member F la lbl new _ here) range) as [eqn write].
   split;[exact eqn|intros _;exact write].
Qed.
End Library.

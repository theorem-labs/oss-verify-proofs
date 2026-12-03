(*                      (                     , sites/au/report_siteGP_r2.TAKEN;            's approved design       ): the PROOF of the
   AU site                                     (         ,         ), module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.
   report_siteGP_r2_proof. It is the theorem of the route kit D17b/DUAU/Tr2/Sp/A_rsiteA (the AU port of the 11-15 Both
   DUA/Sp/A_rsiteA.report_siteA, over the walk kit D17b/DUAU/Tr2/Sp/A_reportWA), which proves report_siteGP_r2_stmt directly:
     report_siteGP_r2_proof : forall {rc} librep hp AI glob_shzA,
       LR_FRAME (A_minvA's librep law) -> LR_VM (A_minvA's librep law) ->
       Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (its al_gs_frame / al_aci_file / al_aci_buf) ->
       Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA ->
       Sites.report_siteGP_r2.report_siteGP_r2_stmt librep hp AI glob_shzA.
   The four premises are the 11-15 proof's Section hypotheses (A_rsiteA.v: LR_FRAME, LR_VM, GS_FRAME, ACI_FILE, ACI_BUF, NOTE),
   the three image laws now ONE record (LAWS). librep / hp stay free (a site); the composition discharges the premises. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require report_siteGP_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_rsiteA.

Definition report_siteGP_r2_proof := @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_rsiteA.report_siteA.

(*                     (claim              ;           's assignment           and its     fix          ): VERSION 2 of
   D17b/DUA/Tr2/Sp/H_flagP.v, SUPERSEDES          (v1 restated the 33 names verbatim). THE ONE IMPORT POINT of the image-free
   operand model (the u8, obyte, u16, u32 and flag families, srliw1_small, flag_ok, flag_ok_next) for the r2 ASan kits
   (A_inlrdV, ASegKitA, ArmKit25A).
   It DEFINES NOTHING: every name has its one copy in       (RULING    ), re-exported here:
   - u8_val u8_pc u8_val_range u8_pc_mono u8_wf u8_pre u8_pre_next: D17b/DU/Sp/U_u8 (an r2 module: its DUImg is the relocated r2
     UBSan image); obyte obyte_range u32_fun u32_val u32_pc u32_bounds u32_wf u8_val_obyte u8_pc_obyte: D17b/DU/Sp/U_u32;
     u16_fun u16_val u16_pc u16_bounds u16_wf u16_pre_next: D17b/DU/Sp/H_u16;
   - flag_bits flag_nbits flag_pc flag_val flag_vmc flag_ok: D17b/DU/Tr2/Sites/dsl_flag_spec_r2 (         ; H_flag's text, the
     same bodies as 11-15         D17b/DU/Sp/H_flag.v l.26-67, compared word for word);
   - flag_ranges flag_wf flag_pre_next srliw1_small flag_ok_next: D17b/DU/Tr2/Sp/P_aflag (which Exports the two above).
   Those modules Import (never Export) the UBSan image, so an ASan text importing this one keeps DAImg's psegs. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Export U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites Require Export dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Export P_aflag.

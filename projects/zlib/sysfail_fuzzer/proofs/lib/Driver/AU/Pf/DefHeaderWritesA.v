(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import CellBridge.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Stores.
Context {rc:runConstT}.
Variables (Q:machine_state->Prop)(R:footprint)(m:mem)(fr:bvmap 5 word)(fc:bv 32).
Lemma read_after byteaddr (mx:mem) W : ov_read_bytes psegsAUS m (wa byteaddr) 1=Some [Z_to_bv 8 0] ->
 munch W m mx -> 0<=byteaddr<2^64 -> outside W byteaddr -> ov_read_bytes psegsAUS mx (wa byteaddr) 1=Some [Z_to_bv 8 0].
Proof.
 intros old writes bound intact. cbn [ov_read_bytes] in old |- *.
 rewrite (writes (wa byteaddr)) by (rewrite Mem.wa_unsigned by lia;exact intact). exact old.
Qed.
Lemma text (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31:word) :
 0<=hb -> hb+4<=2^64 -> hb mod 8=0 -> 0<=value<2^32 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m hb [C4 old] -> rng R hb 4 ->
 0<=shadow_of hb<2^64 -> ov_read_bytes psegsAUS m (wa (shadow_of hb)) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of hb) 1 ->
 (forall mx (r11 r12:word), munch [(hb,hb+4)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
     rw_cells psegsAUS mx hb [C4(wz value)] ->
     evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) r11 r12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x2180))) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x215c))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [(hb,hb+4)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 assert (mask:Z.land hb 7=0) by (change (Z.land hb (Z.ones 3)=0);rewrite Z.land_ones by lia;exact align). zstep. rewrite ?mask. zstep. try brlit.
 unfold shadow_of in shadow,shbound,shrange.
 do 2 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma time (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31:word) :
 0<=hb -> (hb+8)+8<=2^64 -> hb mod 8=0 -> 0<=value<2^64 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m (hb+8) [C8 old] -> rng R (hb+8) 8 ->
 0<=shadow_of (hb+8)<2^64 -> ov_read_bytes psegsAUS m (wa (shadow_of (hb+8))) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of (hb+8)) 1 ->
 (forall mx (r11 r12:word), munch [((hb+8),(hb+8)+8)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
     rw_cells psegsAUS mx (hb+8) [C8(wz value)] ->
     evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) r11 r12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x21a8))) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x218c))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [((hb+8),(hb+8)+8)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 3 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma os (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31:word) :
 0<=hb -> (hb+20)+4<=2^64 -> hb mod 8=0 -> 0<=value<2^32 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m (hb+20) [C4 old] -> rng R (hb+20) 4 ->
 0<=shadow_of (hb+20)<2^64 -> ov_read_bytes psegsAUS m (wa (shadow_of (hb+20))) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of (hb+20)) 1 ->
 (forall mx (r11 r12:word), munch [((hb+20),(hb+20)+4)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
     rw_cells psegsAUS mx (hb+20) [C4(wz value)] ->
     evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) r11 r12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x21cc))) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x21b0))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [((hb+20),(hb+20)+4)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 3 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma name (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31:word) :
 0<=hb -> hb+8<=2^64 -> hb mod 8=0 -> 0<=value<2^64 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m hb [C8 old] -> rng R hb 8 ->
 0<=shadow_of hb<2^64 -> ov_read_bytes psegsAUS m (wa (shadow_of hb)) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of hb) 1 ->
 (forall mx (r11:word), munch [(hb,hb+8)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
     rw_cells psegsAUS mx hb [C8(wz value)] ->
     evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) r11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz hb) x23 x24 x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x22f0))) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz hb) x23 x24 x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x22d8))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [(hb,hb+8)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 2 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma comment (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31:word) :
 0<=hb -> hb+8<=2^64 -> hb mod 8=0 -> 0<=value<2^64 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m hb [C8 old] -> rng R hb 8 ->
 0<=shadow_of hb<2^64 -> ov_read_bytes psegsAUS m (wa (shadow_of hb)) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of hb) 1 ->
 (forall mx (r11:word), munch [(hb,hb+8)] m mx -> wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
     rw_cells psegsAUS mx hb [C8(wz value)] ->
     evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) r11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz SHB) (wz hb) x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x2324))) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz SHB) (wz hb) x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x230c))) fc None m (seg_rom psegsAUS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [(hb,hb+8)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 2 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma crc (hb sp value:Z)(old slot:word) (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31:word) :
 0<=hb -> hb+80<=sp -> sp+120<=2^64 -> hb mod 8=0 -> sp mod 8=0 -> 0<=value<2^32 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m (hb+68) [C4 old] -> rw_cells psegsAUS m (sp+64) [C8 slot] ->
 rng R (hb+68) 4 -> rng R (sp+64) 8 ->
 (shadow_of(hb+68)<hb \/ hb+80<=shadow_of(hb+68)) -> 0<=shadow_of(hb+68)<sp -> ov_read_bytes psegsAUS m (wa (shadow_of(hb+68))) 1=Some [Z_to_bv 8 0] -> rng R (shadow_of(hb+68)) 1 ->
 (forall mx (r11:word), munch [(hb+68,hb+72);(sp+64,sp+72)] m mx ->
 wmono psegsAUS m mx -> mem_inv psegsAUS mx -> rw_cells psegsAUS mx (hb+68) [C4(wz value)] -> rw_cells psegsAUS mx (sp+64) [C8 (wz (shadow_of(hb+68)))] ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz value) r11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (hb+68)) x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x221c))) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x21fc))) fc None m (seg_rom psegsAUS)).
Proof.
 intros hlo apart shi ha sa vr mi cell spill data spillrange shadow_apart bound rd sr next.
 pose proof (munch_refl [(hb+68,hb+72);(sp+64,sp+72)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 unfold shadow_of in *.
 do 4 zstep. lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (later:ov_read_bytes psegsAUS mx (wa (Z.shiftr (hb+68) 3+SHB)) 1 = Some [Z_to_bv 8 0]) by (eapply read_after;[exact rd|eassumption|lia|cbn [outside];intuition lia]) end. do 2 zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma extra (hb sp ep len:Z)(old8 old4:word) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31:word) :
 0<=hb -> hb+80<=2^64 -> hb mod 8=0 -> 0<=sp -> sp+120<=2^64 -> sp mod 8=0 -> 0<=ep<2^64 -> 0<=len<2^32 ->
 hb+80<=sp -> mem_inv psegsAUS m -> rw_cells psegsAUS m (sp+80) [C8(wz(hb+32))] -> rng R (sp+80) 8 ->
 rw_cells psegsAUS m (sp+104) [C8(wz len)] -> rng R (sp+104) 8 -> rw_cells psegsAUS m (hb+24) [C8 old8] -> rw_cells psegsAUS m (hb+32) [C4 old4] ->
 rng R (hb+24) 8 -> rng R (hb+32) 4 ->
 0<=shadow_of(hb+24) -> shadow_of(hb+32)+1<=2^64 ->
 (shadow_of(hb+32)+1<=hb \/ hb+80<=shadow_of(hb+24)) ->
 ov_read_bytes psegsAUS m (wa (shadow_of(hb+24))) 1=Some [Z_to_bv 8 0] -> rng R (shadow_of(hb+24)) 1 ->
 ov_read_bytes psegsAUS m (wa (shadow_of(hb+32))) 1=Some [Z_to_bv 8 0] -> rng R (shadow_of(hb+32)) 1 ->
 (forall mx (r10 r11 r13:word), munch [(hb+24,hb+32);(hb+32,hb+36)] m mx ->
 wmono psegsAUS m mx -> mem_inv psegsAUS mx ->
 rw_cells psegsAUS mx (hb+24) [C8(wz ep)] -> rw_cells psegsAUS mx (hb+32) [C4(wz len)] ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) r10 r11 x12 r13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) (wz len) (wz SHB) (wz ep) x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x22b8))) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) (wz len) (wz SHB) (wz ep) x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x227c))) fc None m (seg_rom psegsAUS)).
Proof.
 intros hlow hhigh halign slow shigh salign er lr apron mi slot sr ncell nrange c8 c4 r8 r4 s0 s1 apart rd8 sh8 rd4 sh4 next.
 set (W:=[(hb+24,hb+32);(hb+32,hb+36)]). pose proof (munch_refl W m) as mu. pose proof (wmono_refl psegsAUS m) as mono. unfold W in *.
 assert (inc:shadow_of(hb+24)<=shadow_of(hb+32)) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;apply Z.add_le_mono_r,Z.div_le_mono;lia).
 unfold shadow_of in *.
 do 6 zstep. try brlit. zstep.
 lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
 assert (next_shadow:ov_read_bytes psegsAUS mx (wa (Z.shiftr (hb+32) 3+SHB)) 1=Some [Z_to_bv 8 0]) by
 (eapply read_after;[exact rd4|eassumption|lia|cbn [outside];intuition lia])
 end.
 do 5 zstep. try brlit. zstep. eapply next;eassumption.
Qed.
Lemma flags (hb sp value:Z)(old slot:word) (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31:word) :
 0<=hb -> hb+80<=sp -> sp+120<=2^64 -> hb mod 8=0 -> sp mod 8=0 -> 0<=value<2^32 -> mem_inv psegsAUS m ->
 rw_cells psegsAUS m (hb+16) [C4 old] -> rw_cells psegsAUS m (sp+72) [C8 slot] ->
 rng R (hb+16) 4 -> rng R (sp+72) 8 ->
 (shadow_of(hb+16)<hb \/ hb+80<=shadow_of(hb+16)) -> 0<=shadow_of(hb+16)<sp -> ov_read_bytes psegsAUS m (wa (shadow_of(hb+16))) 1=Some [Z_to_bv 8 0] -> rng R (shadow_of(hb+16)) 1 ->
 (forall mx (r11 r12:word), munch [(hb+16,hb+20);(sp+72,sp+80)] m mx ->
 wmono psegsAUS m mx -> mem_inv psegsAUS mx -> rw_cells psegsAUS mx (hb+16) [C4(wz value)] -> rw_cells psegsAUS mx (sp+72) [C8 x22] ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz value) r11 r12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x21f4))) fc None mx (seg_rom psegsAUS))) ->
 evtFA psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 (wz SHB) x27 x28 x29 x30 x31) fr (wz (addr! (AddrAUS.f_dsl_step+0x21d4))) fc None m (seg_rom psegsAUS)).
Proof.
 intros hlo apart shi ha sa vr mi cell spill data spillrange shadow_apart bound rd sr next.
 pose proof (munch_refl [(hb+16,hb+20);(sp+72,sp+80)] m) as mu. pose proof (wmono_refl psegsAUS m) as mono.
 unfold shadow_of in *.
 do 5 zstep. try brlit. do 2 zstep.
 eapply next;eassumption.
Qed.
End Stores.

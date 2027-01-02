(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA ASegKitA A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import CellBridge.
Import ListNotations. Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section Stores.
Context {rc:runConstT}.
Variables (Q:machine_state->Prop)(R:footprint)(m:mem)(fr:bvmap 5 word)(fc:bv 32).
Lemma read_after byteaddr (mx:mem) W : ov_read_bytes psegsAS m (wa byteaddr) 1=Some [Z_to_bv 8 0] ->
 munch W m mx -> 0<=byteaddr<2^64 -> outside W byteaddr -> ov_read_bytes psegsAS mx (wa byteaddr) 1=Some [Z_to_bv 8 0].
Proof.
 intros old writes bound intact. cbn [ov_read_bytes] in old |- *.
 rewrite (writes (wa byteaddr)) by (rewrite Mem.wa_unsigned by lia;exact intact). exact old.
Qed.
Lemma text (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x28 x29 x30 x31:word) :
 0<=hb -> hb+4<=2^64 -> hb mod 8=0 -> 0<=value<2^32 -> mem_inv psegsAS m ->
 rw_cells psegsAS m hb [C4 old] -> rng R hb 4 ->
 0<=shadow_of hb<2^64 -> ov_read_bytes psegsAS m (wa (shadow_of hb)) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of hb) 1 ->
 (forall mx (r11:word), munch [(hb,hb+4)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
     rw_cells psegsAS mx hb [C4(wz value)] ->
     evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) r11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x53d0))) fc None mx (seg_rom psegsAS))) ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x53bc))) fc None m (seg_rom psegsAS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [(hb,hb+4)] m) as mu. pose proof (wmono_refl psegsAS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 2 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma time (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x28 x29 x30 x31:word) :
 0<=hb -> (hb+8)+8<=2^64 -> hb mod 8=0 -> 0<=value<2^64 -> mem_inv psegsAS m ->
 rw_cells psegsAS m (hb+8) [C8 old] -> rng R (hb+8) 8 ->
 0<=shadow_of (hb+8)<2^64 -> ov_read_bytes psegsAS m (wa (shadow_of (hb+8))) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of (hb+8)) 1 ->
 (forall mx (r11 r12:word), munch [((hb+8),(hb+8)+8)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
     rw_cells psegsAS mx (hb+8) [C8(wz value)] ->
     evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) r11 r12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x53f4))) fc None mx (seg_rom psegsAS))) ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x53d8))) fc None m (seg_rom psegsAS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [((hb+8),(hb+8)+8)] m) as mu. pose proof (wmono_refl psegsAS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 3 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma os (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x28 x29 x30 x31:word) :
 0<=hb -> (hb+20)+4<=2^64 -> hb mod 8=0 -> 0<=value<2^32 -> mem_inv psegsAS m ->
 rw_cells psegsAS m (hb+20) [C4 old] -> rng R (hb+20) 4 ->
 0<=shadow_of (hb+20)<2^64 -> ov_read_bytes psegsAS m (wa (shadow_of (hb+20))) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of (hb+20)) 1 ->
 (forall mx (r11 r15:word), munch [((hb+20),(hb+20)+4)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
     rw_cells psegsAS mx (hb+20) [C4(wz value)] ->
     evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 r11 x12 x13 (wz value) r15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x5494))) fc None mx (seg_rom psegsAS))) ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 (wz value) x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x547c))) fc None m (seg_rom psegsAS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [((hb+20),(hb+20)+4)] m) as mu. pose proof (wmono_refl psegsAS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 3 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma flags (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x28 x29 x30 x31:word) :
 0<=hb -> (hb+16)+4<=2^64 -> hb mod 8=0 -> 0<=value<2^32 -> mem_inv psegsAS m ->
 rw_cells psegsAS m (hb+16) [C4 old] -> rng R (hb+16) 4 ->
 0<=shadow_of (hb+16)<2^64 -> ov_read_bytes psegsAS m (wa (shadow_of (hb+16))) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of (hb+16)) 1 ->
 (forall mx (r10 r12:word), munch [((hb+16),(hb+16)+4)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
     rw_cells psegsAS mx (hb+16) [C4(wz value)] ->
     evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 r10 (wz value) r12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x550c))) fc None mx (seg_rom psegsAS))) ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz value) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x54f4))) fc None m (seg_rom psegsAS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [((hb+16),(hb+16)+4)] m) as mu. pose proof (wmono_refl psegsAS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 3 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma name (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31:word) :
 0<=hb -> hb+8<=2^64 -> hb mod 8=0 -> 0<=value<2^64 -> mem_inv psegsAS m ->
 rw_cells psegsAS m hb [C8 old] -> rng R hb 8 ->
 0<=shadow_of hb<2^64 -> ov_read_bytes psegsAS m (wa (shadow_of hb)) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of hb) 1 ->
 (forall mx (r11:word), munch [(hb,hb+8)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
     rw_cells psegsAS mx hb [C8(wz value)] ->
     evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) r11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz hb) (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x55fc))) fc None mx (seg_rom psegsAS))) ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz hb) (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x55e4))) fc None m (seg_rom psegsAS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [(hb,hb+8)] m) as mu. pose proof (wmono_refl psegsAS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 2 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma comment (hb value:Z)(old:word) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x28 x29 x30 x31:word) :
 0<=hb -> hb+8<=2^64 -> hb mod 8=0 -> 0<=value<2^64 -> mem_inv psegsAS m ->
 rw_cells psegsAS m hb [C8 old] -> rng R hb 8 ->
 0<=shadow_of hb<2^64 -> ov_read_bytes psegsAS m (wa (shadow_of hb)) 1=Some [Z_to_bv 8 0] ->
 rng R (shadow_of hb) 1 ->
 (forall mx (r11:word), munch [(hb,hb+8)] m mx -> wmono psegsAS m mx -> mem_inv psegsAS mx ->
     rw_cells psegsAS mx hb [C8(wz value)] ->
     evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) r11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz hb) x24 x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x5630))) fc None mx (seg_rom psegsAS))) ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz hb) x24 x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x5618))) fc None m (seg_rom psegsAS)).
Proof.
 intros low high align vr mi cell data shbound shadow shrange next.
 pose proof (munch_refl [(hb,hb+8)] m) as mu. pose proof (wmono_refl psegsAS m) as mono.
 
 unfold shadow_of in shadow,shbound,shrange.
 do 2 zstep. zstep. zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma crc (hb sp value:Z)(old slot:word) (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x28 x29 x30 x31:word) :
 0<=hb -> hb+80<=sp -> sp+120<=2^64 -> hb mod 8=0 -> sp mod 8=0 -> 0<=value<2^32 -> mem_inv psegsAS m ->
 rw_cells psegsAS m (hb+68) [C4 old] -> rw_cells psegsAS m (sp+72) [C8 slot] ->
 rng R (hb+68) 4 -> rng R (sp+72) 8 ->
 (shadow_of(hb+68)<hb \/ hb+80<=shadow_of(hb+68)) -> 0<=shadow_of(hb+68)<sp -> ov_read_bytes psegsAS m (wa (shadow_of(hb+68))) 1=Some [Z_to_bv 8 0] -> rng R (shadow_of(hb+68)) 1 ->
 (forall mx (r11:word), munch [(hb+68,hb+72);(sp+72,sp+80)] m mx ->
 wmono psegsAS m mx -> mem_inv psegsAS mx -> rw_cells psegsAS mx (hb+68) [C4(wz value)] -> rw_cells psegsAS mx (sp+72) [C8 (wz (shadow_of(hb+68)))] ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz value) r11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (hb+68)) x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x5530))) fc None mx (seg_rom psegsAS))) ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz value) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) x25 x26 (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x5514))) fc None m (seg_rom psegsAS)).
Proof.
 intros hlo apart shi ha sa vr mi cell spill data spillrange shadow_apart bound rd sr next.
 pose proof (munch_refl [(hb+68,hb+72);(sp+72,sp+80)] m) as mu. pose proof (wmono_refl psegsAS m) as mono.
 unfold shadow_of in *.
 do 4 zstep. lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (later:ov_read_bytes psegsAS mx (wa (Z.shiftr (hb+68) 3+SHB)) 1 = Some [Z_to_bv 8 0]) by (eapply read_after;[exact rd|eassumption|lia|cbn [outside];intuition lia]) end. do 2 zstep. try brlit. zstep.
 eapply next;eassumption.
Qed.
Lemma extra (hb sp ep len:Z)(old8 old4:word) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x28 x29 x30 x31:word) :
 0<=hb -> hb+80<=2^64 -> hb mod 8=0 -> 0<=sp -> sp+120<=2^64 -> sp mod 8=0 -> 0<=ep<2^64 -> 0<=len<2^32 ->
 hb+80<=sp -> mem_inv psegsAS m -> rw_cells psegsAS m (sp+80) [C8(wz(hb+32))] -> rng R (sp+80) 8 ->
 rw_cells psegsAS m (hb+24) [C8 old8] -> rw_cells psegsAS m (hb+32) [C4 old4] ->
 rng R (hb+24) 8 -> rng R (hb+32) 4 ->
 0<=shadow_of(hb+24) -> shadow_of(hb+32)+1<=2^64 ->
 (shadow_of(hb+32)+1<=hb \/ hb+80<=shadow_of(hb+24)) ->
 ov_read_bytes psegsAS m (wa (shadow_of(hb+24))) 1=Some [Z_to_bv 8 0] -> rng R (shadow_of(hb+24)) 1 ->
 ov_read_bytes psegsAS m (wa (shadow_of(hb+32))) 1=Some [Z_to_bv 8 0] -> rng R (shadow_of(hb+32)) 1 ->
 (forall mx (r10 r11 r12:word), munch [(hb+24,hb+32);(hb+32,hb+36)] m mx ->
 wmono psegsAS m mx -> mem_inv psegsAS mx ->
 rw_cells psegsAS mx (hb+24) [C8(wz ep)] -> rw_cells psegsAS mx (hb+32) [C4(wz len)] ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) r10 r11 r12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) (wz ep) (wz len) (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x55c4))) fc None mx (seg_rom psegsAS))) ->
 evtFA psegsAS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz hb) (wz ep) (wz len) (wz SHB) x28 x29 x30 x31) fr (wz (addr! (AddrAS.f_dsl_step+0x5590))) fc None m (seg_rom psegsAS)).
Proof.
 intros hlow hhigh halign slow shigh salign er lr apron mi slot sr c8 c4 r8 r4 s0 s1 apart rd8 sh8 rd4 sh4 next.
 set (W:=[(hb+24,hb+32);(hb+32,hb+36)]). pose proof (munch_refl W m) as mu. pose proof (wmono_refl psegsAS m) as mono. unfold W in *.
 assert (inc:shadow_of(hb+24)<=shadow_of(hb+32)) by (unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;apply Z.add_le_mono_r,Z.div_le_mono;lia).
 unfold shadow_of in *.
 do 6 zstep. try brlit. zstep.
 lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
 assert (next_shadow:ov_read_bytes psegsAS mx (wa (Z.shiftr (hb+32) 3+SHB)) 1=Some [Z_to_bv 8 0]) by
 (eapply read_after;[exact rd4|eassumption|lia|cbn [outside];intuition lia])
 end.
 do 4 zstep. try brlit. zstep. eapply next;eassumption.
Qed.
End Stores.

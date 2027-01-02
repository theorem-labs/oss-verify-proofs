(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import CkAImg CkATables CkAShadow CkAIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import ck_call_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import CkBridgeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_a26SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ChecksumWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require ck_call_siteSA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require AdlA_closed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import ChecksumSitesAU.
Definition checksum_spill D n cut bs (w24 w88 : word) :=
  [wz (ChecksumSitesAU.ac26 n cut bs); w24; wz (ChecksumSitesAU.cc26 D n cut bs); wz (ChecksumSitesAU.gen26 n cut); wz (ChecksumSitesAU.a2_26 cut bs);
   wz (ChecksumSitesAU.c26 D bs); wz (ChecksumSitesAU.c26 D bs); wz (ChecksumSitesAU.a26 bs); wz (ChecksumSitesAU.a26 bs); w88].

Section ChecksumBand.
  Context {rc : runConstT}.
  Local Ltac even_pc := first [split; [apply Z.leb_le|apply Z.ltb_lt]; vm_compute; reflexivity | vm_compute; reflexivity].
  Local Ltac bounded_arithmetic :=
    first [lia | rewrite len_lo26 by lia; lia | rewrite len_hi26 by lia; lia
           | rewrite Z.mod_small by lia; lia | rewrite len_lo26 by lia; rewrite Z.mod_small by lia; lia
           | rewrite len_hi26 by lia; rewrite Z.mod_small by lia; lia ].
  Local Ltac current C := first [assumption | exact (cs26_mi C) | exact (cs26_sc C) | exact (cs26_spill C)
                               | bounded_arithmetic ].
  Lemma checksum_calls : forall (Q : machine_state -> Prop) (RNG : footprint) (lo S1 D n cut : Z)
      (bs : list Z) (m0 m : mem) (w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 : word)
      (gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 ra : word)
      (FR : bvmap 5 word) (fc : bv 32),
    K26 RNG lo S1 D bs -> Z.of_nat (length bs) = n -> 0 <= cut <= n ->
    cs26 RNG lo S1 D bs m0 m [w16;w24;w32;w40;w48;w56;w64;w72;w80;w88] ->
    (forall (m' : mem) (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word),
       cs26 RNG lo S1 D bs m0 m' (checksum_spill D n cut bs w24 w88) ->
       evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step + 0x2cc4))) (wz S1) gp tp u0 u1 u2 s0 (wz S1)
           (wz (ChecksumSitesAU.cg26 D n cut bs)) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 (wz (ChecksumSitesAU.cc26 D n cut bs)) (wz cut) (wz (ChecksumSitesAU.a1_26 cut bs))
           (wz (n - cut)) (wz n) (wz (ChecksumSitesAU.c1_26 D cut bs)) (wz (ChecksumSitesAU.c2_26 D cut bs)) u3 u4 u5 u6)
           FR (wz (addr! (AddrAUS.f_dsl_step + 0x2cc4))) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR ra (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz cut) a1 a2 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 (wz ChecksumWalkAU.sc_page) (wz n) s10 s11 t3 t4 t5 t6)
        FR (wz (addr! (AddrAUS.f_dsl_step + 0x2b28))) fc None m (seg_rom psegsAUS)).
  Proof.
    pose (CK := ck_call_siteSA_proof.ck_call_siteSA_of AdlA_closed.adler32_z_A AdlA_closed.adler32_z_null_A).
    intros until fc. intros K LN CUT C0 END.
    pose proof K as (KH & IH & LS & S0 & SH & S16 & RS & RI & RIS & RSP & RIM & D1 & DL & BL & FB).
    assert (S8 : S1 mod 8 = 0) by (clear - S16; Z.div_mod_to_equations; lia).
    assert (NB : n <= 8192) by lia.
    assert (CUTL : 0 <= cut <= Z.of_nat (length bs)) by lia.
    pose proof (ranges26 D n cut bs FB LN NB CUT) as (Ra & Rc & Ra1 & Ra2 & Rc1 & Rc2 & Rg & Gnz & Rac & Rcc & Rcg).
    unfold ChecksumSitesAU.a26, ChecksumSitesAU.c26, ChecksumSitesAU.a1_26, ChecksumSitesAU.a2_26, ChecksumSitesAU.c1_26, ChecksumSitesAU.c2_26, ChecksumSitesAU.ac26, ChecksumSitesAU.cc26, ChecksumSitesAU.gen26, ChecksumSitesAU.cg26 in *.
    eapply (ChecksumWalkAU.call_1 Q RNG m FR fc).
    eapply (cs_adler32_null CK); [exact K|exact C0|even_pc|even_pc|].
    intros m1 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C1.
    eapply (ChecksumWalkAU.call_2 Q RNG m1 FR fc D n); [current C1 ..|].
    eapply (cs_adler32 CK); [exact K|exact C1|even_pc|even_pc|exact (cs26_buf C1)|current C1 ..|].
    intros m2 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C2.
    eapply (ChecksumWalkAU.call_3 Q RNG m2 FR fc  S1 w16 w24 w32 w40 w48 w56 w64 w72 w80 w88); [current C2 ..|].
    intros sm3 MU3 WM3 MI3 FW3.
    pose proof (cs26_store RNG lo S1 D bs m0 m2 sm3 [w16; w24; w32; w40; w48; w56; w64; w72; w80; w88]
       [w16; w24; w32; w40; w48; w56; w64; w72; (wz (ChecksumSitesAU.a26 bs)); w88] K C2 MU3 WM3 MI3 FW3 eq_refl) as S3.
    eapply (cs_adler32_z_null CK); [exact K|exact S3|even_pc|even_pc|].
    intros m3 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C3.
    eapply (ChecksumWalkAU.call_4 Q RNG m3 FR fc D); [current C3 ..|].
    eapply (cs_adler32_z CK); [exact K|exact C3|even_pc|even_pc|exact (cs26_buf C3)|current C3 ..|].
    intros m4 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C4.
    eapply (ChecksumWalkAU.call_5 Q RNG m4 FR fc  S1 w16 w24 w32 w40 w48 w56 w64 w72 (wz (ChecksumSitesAU.a26 bs)) w88); [current C4 ..|].
    intros sm5 MU5 WM5 MI5 FW5.
    pose proof (cs26_store RNG lo S1 D bs m0 m4 sm5 [w16; w24; w32; w40; w48; w56; w64; w72; (wz (ChecksumSitesAU.a26 bs)); w88]
       [w16; w24; w32; w40; w48; w56; w64; (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88] K C4 MU5 WM5 MI5 FW5 eq_refl) as S5.
    eapply (cs_crc32_null CK); [exact K|exact S5|even_pc|even_pc|].
    intros m5 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C5.
    eapply (ChecksumWalkAU.call_6 Q RNG m5 FR fc D); [current C5 ..|].
    eapply (cs_crc32 CK); [exact K|exact C5|even_pc|even_pc|exact (cs26_buf C5)|current C5 ..|].
    intros m6 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C6.
    eapply (ChecksumWalkAU.call_7 Q RNG m6 FR fc  S1 w16 w24 w32 w40 w48 w56 w64 (wz (ChecksumSitesAU.a26 bs)) (wz (ChecksumSitesAU.a26 bs)) w88); [current C6 ..|].
    intros sm7 MU7 WM7 MI7 FW7.
    pose proof (cs26_store RNG lo S1 D bs m0 m6 sm7 [w16; w24; w32; w40; w48; w56; w64; (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88]
       [w16; w24; w32; w40; w48; w56; (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88] K C6 MU7 WM7 MI7 FW7 eq_refl) as S7.
    eapply (cs_crc32_z_null CK); [exact K|exact S7|even_pc|even_pc|].
    intros m7 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C7.
    eapply (ChecksumWalkAU.call_8 Q RNG m7 FR fc D); [current C7 ..|].
    eapply (cs_crc32_z CK); [exact K|exact C7|even_pc|even_pc|exact (cs26_buf C7)|current C7 ..|].
    intros m8 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C8.
    eapply (ChecksumWalkAU.call_9 Q RNG m8 FR fc  S1 w16 w24 w32 w40 w48 w56 (wz (ChecksumSitesAU.c26 D bs)) (wz (ChecksumSitesAU.a26 bs)) (wz (ChecksumSitesAU.a26 bs)) w88); [current C8 ..|].
    intros sm9 MU9 WM9 MI9 FW9.
    pose proof (cs26_store RNG lo S1 D bs m0 m8 sm9 [w16; w24; w32; w40; w48; w56; (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88]
       [w16; w24; w32; w40; w48; (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88] K C8 MU9 WM9 MI9 FW9 eq_refl) as S9.
    eapply (cs_adler32_null CK); [exact K|exact S9|even_pc|even_pc|].
    intros m9 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C9.
    eapply (ChecksumWalkAU.call_10 Q RNG m9 FR fc D); [current C9 ..|].
    eapply (cs_adler32 CK); [exact K|exact C9|even_pc|even_pc|exact (ck_buf_lo26 RNG m9 D bs cut (cs26_buf C9) CUTL)|current C9 ..|].
    intros m10 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C10.
    eapply (ChecksumWalkAU.call_11 Q RNG m10 FR fc).
    eapply (cs_adler32_null CK); [exact K|exact C10|even_pc|even_pc|].
    intros m11 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C11.
    eapply (ChecksumWalkAU.call_12 Q RNG m11 FR fc D n cut); [current C11 ..|].
    replace (cut + D) with (D + cut) by lia.
    eapply (cs_adler32 CK); [exact K|exact C11|even_pc|even_pc|exact (ck_buf_hi26 RNG m11 D bs cut (cs26_buf C11) CUTL)|current C11 ..|].
    intros m12 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C12.
    eapply (ChecksumWalkAU.call_13 Q RNG m12 FR fc).
    eapply (cs_crc32_null CK); [exact K|exact C12|even_pc|even_pc|].
    intros m13 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C13.
    eapply (ChecksumWalkAU.call_14 Q RNG m13 FR fc D); [current C13 ..|].
    eapply (cs_crc32 CK); [exact K|exact C13|even_pc|even_pc|exact (ck_buf_lo26 RNG m13 D bs cut (cs26_buf C13) CUTL)|current C13 ..|].
    intros m14 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C14.
    eapply (ChecksumWalkAU.call_15 Q RNG m14 FR fc).
    eapply (cs_crc32_null CK); [exact K|exact C14|even_pc|even_pc|].
    intros m15 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C15.
    eapply (ChecksumWalkAU.call_16 Q RNG m15 FR fc D n cut); [current C15 ..|].
    replace (cut + D) with (D + cut) by lia.
    eapply (cs_crc32 CK); [exact K|exact C15|even_pc|even_pc|exact (ck_buf_hi26 RNG m15 D bs cut (cs26_buf C15) CUTL)|current C15 ..|].
    intros m16 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C16.
    eapply (ChecksumWalkAU.call_17 Q RNG m16 FR fc).
    eapply (cs_adler32_combine CK); [exact K|exact C16|even_pc|even_pc|current C16 ..|].
    intros ? ? ? ? ? ? ? ? ? ? ? ? ? ?.
    eapply (ChecksumWalkAU.call_18 Q RNG m16 FR fc  S1 w16 w24 w32 w40 w48 (wz (ChecksumSitesAU.c26 D bs)) (wz (ChecksumSitesAU.c26 D bs)) (wz (ChecksumSitesAU.a26 bs)) (wz (ChecksumSitesAU.a26 bs)) w88); [current C16 ..|].
    intros sm18 MU18 WM18 MI18 FW18.
    pose proof (cs26_store RNG lo S1 D bs m0 m16 sm18 [w16; w24; w32; w40; w48; (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88]
       [(wz (ChecksumSitesAU.ac26 n cut bs)); w24; w32; w40; (wz (ChecksumSitesAU.a2_26 cut bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88] K C16 MU18 WM18 MI18 FW18 eq_refl) as S18.
    eapply (cs_crc32_combine CK); [exact K|exact S18|even_pc|even_pc|current S18 ..|].
    intros m18 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C18.
    eapply (ChecksumWalkAU.call_19 Q RNG m18 FR fc  S1 (wz (ChecksumSitesAU.ac26 n cut bs)) w24 w32 w40 (wz (ChecksumSitesAU.a2_26 cut bs)) (wz (ChecksumSitesAU.c26 D bs)) (wz (ChecksumSitesAU.c26 D bs)) (wz (ChecksumSitesAU.a26 bs)) (wz (ChecksumSitesAU.a26 bs)) w88); [current C18 ..|].
    intros sm19 MU19 WM19 MI19 FW19.
    pose proof (cs26_store RNG lo S1 D bs m0 m18 sm19 [(wz (ChecksumSitesAU.ac26 n cut bs)); w24; w32; w40; (wz (ChecksumSitesAU.a2_26 cut bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88]
       [(wz (ChecksumSitesAU.ac26 n cut bs)); w24; (wz (ChecksumSitesAU.cc26 D n cut bs)); w40; (wz (ChecksumSitesAU.a2_26 cut bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88] K C18 MU19 WM19 MI19 FW19 eq_refl) as S19.
    eapply (cs_crc32_combine_gen CK); [exact K|exact S19|even_pc|even_pc|current S19 ..|].
    intros m19 ? ? ? ? ? ? ? ? ? ? ? ? ? ? C19.
    eapply (ChecksumWalkAU.call_20 Q RNG m19 FR fc  S1 (wz (ChecksumSitesAU.ac26 n cut bs)) w24 (wz (ChecksumSitesAU.cc26 D n cut bs)) w40 (wz (ChecksumSitesAU.a2_26 cut bs)) (wz (ChecksumSitesAU.c26 D bs)) (wz (ChecksumSitesAU.c26 D bs)) (wz (ChecksumSitesAU.a26 bs)) (wz (ChecksumSitesAU.a26 bs)) w88); [current C19 ..|].
    intros sm20 MU20 WM20 MI20 FW20.
    pose proof (cs26_store RNG lo S1 D bs m0 m19 sm20 [(wz (ChecksumSitesAU.ac26 n cut bs)); w24; (wz (ChecksumSitesAU.cc26 D n cut bs)); w40; (wz (ChecksumSitesAU.a2_26 cut bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88]
       [(wz (ChecksumSitesAU.ac26 n cut bs)); w24; (wz (ChecksumSitesAU.cc26 D n cut bs)); (wz (ChecksumSitesAU.gen26 n cut)); (wz (ChecksumSitesAU.a2_26 cut bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.c26 D bs)); (wz (ChecksumSitesAU.a26 bs)); (wz (ChecksumSitesAU.a26 bs)); w88] K C19 MU20 WM20 MI20 FW20 eq_refl) as S20.
    eapply (cs_crc32_combine_op CK); [even_pc|even_pc|current S20 ..|].
    intros ? ? ? ? ? ? ? ? ? ? ? ? ? ?.
    apply END. exact S20.
  Qed.
End ChecksumBand.

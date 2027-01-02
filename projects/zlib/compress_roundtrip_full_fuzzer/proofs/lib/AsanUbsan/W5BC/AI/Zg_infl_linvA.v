(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N6a]         P4             NEW W5B text, hand carried from
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_linvA.v to RT-both:
   W5A -> W5B modules, LINV = W5B
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_defsLA.LINV (each disjunct with
     the both lineage's bk_ok), and bk_ok added as
   the conclusion's last conjunct. What the A leave reads of the loop's invariant LINV (PATG, PATG0 or PATGz at
   ixP X): PATG's shape, the wbits link guarded by the window, the window size bound, and bk_ok. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zn_win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.Inflate ubsan_halts.Z.RefInflateSafeD
  ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateArmLib ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.   (* bk_ok *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Import ListNotations.
Open Scope Z_scope.

Lemma LINV_leaveA : forall X w, ix_ok X -> WINV w -> LINV X w ->
  let s := w_s w in let r := w_r w in
  Zg_infl_defs.WRAPR (is_wrap s) /\ (is_window_blk s <> None -> is_wbits s = ix_wb X) /\ is_head s = 0
  /\ (Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)
      \/ ((is_flags s = -1 \/ (FLAGS <= is_mode s <= HCRC) \/ is_mode s = BAD)
          /\ (is_mode s = HEAD \/ is_mode s = BAD \/ (FLAGS <= is_mode s <= HCRC)) /\ ir_put r = 0 /\ ir_out r = ir_left r))
  /\ (~ (FLAGS <= is_mode s <= HCRC) \/ ir_put r = 0)
  /\ (is_window_blk s <> None -> Z_infl_defs.ix_hasw (ixP X) = true)
  /\ ic_input (w_c w) = Z_infl_defs.ix_input (ixP X) /\ arr_len (Z_infl_defs.ix_input (ixP X)) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (Z_infl_defs.ix_rest0 (ixP X))) /\ Z.of_nat (length (Z_infl_defs.ix_rest0 (ixP X))) < 2^31
  /\ Z_infl_defs.ISR s
  /\ Z_infl_defs.OBYT (ixP X) w
  /\ 0 <= is_wsize s <= 32768
  /\ bk_ok s.
Proof.
  intros X [s c r] XO HW HL. pose proof (LINV_bk X (mkW s c r) HL) as BK. cbn [w_s] in BK.
  pose proof (LINV_P X (mkW s c r) HL) as [HP|[HP|HP]]; cbv zeta; cbn [w_s w_c w_r] in *.
  - pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
    cbn [ixP Z_infl_defs.ix_wb] in Pwb.
    pose proof HW as (HCORE & _). cbn [w_s] in HCORE.
    assert (RWS : 0 <= is_wsize s <= 32768).
    { destruct HCORE as (_ & _ & C3 & _ & _ & _ & C7 & _). destruct (Z.eq_dec (is_wsize s) 0) as [E|NE]; [lia|].
      pose proof (xo_wb _ XO) as XWB0. rewrite (C3 NE), Pwb.
      rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zn_win.shl32_1_pow (ix_wb X))
        by lia.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zn_win.pow_wb_range _
        XWB0). lia. }
    split; [exact Pw|]. split; [intros _; exact Pwb|]. split; [exact Phd|].
    split. { destruct Pfl as [F|(F1 & F2 & F3 & F4)]; [left; exact F| right].
             split; [left; exact F1|]. split; [destruct F2 as [E|E]; [left| right; left]; exact E|]. split; assumption. }
    split; [left; exact Pgz|].
    split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact POBY|]. split; [exact RWS| exact BK].
  - pose proof HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POBY). cbn [w_s w_c w_r] in *.
    split; [right; exact P1|]. split; [intros NE; exfalso; exact (NE P6)|]. split; [exact P2|].
    split. { right. split; [left; exact P3|]. split; [destruct P9 as [(M & _)|(M & _)]; [left| right; left]; exact M|]. split; assumption. }
    split. { left. destruct P9 as [(M & _)|(M & _)]; rewrite M; unfold HEAD, BAD, FLAGS, HCRC; lia. }
    split; [intros NE; exfalso; exact (NE P6)|].
    split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact POBY|]. split; [rewrite P8; lia| exact BK].
  - pose proof HP as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & _). cbn [w_s w_c w_r] in *.
    cbn [ixP Z_infl_defs.ix_wb] in P2.
    pose proof HW as (HCORE & _). cbn [w_s] in HCORE.
    assert (RWS : 0 <= is_wsize s <= 32768).
    { destruct HCORE as (_ & _ & C3 & _ & _ & _ & C7 & _). destruct (Z.eq_dec (is_wsize s) 0) as [E|NE]; [lia|].
      pose proof (xo_wb _ XO) as XWB0. rewrite (C3 NE), P2.
      rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zn_win.shl32_1_pow (ix_wb X))
        by lia.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5N.P.Zn_win.pow_wb_range _
        XWB0). lia. }
    split; [unfold Zg_infl_defs.WRAPR, Zg_infl_defs.WRAPOK; lia|]. split; [intros _; exact P2|]. split; [exact P3|].
    split. { right. split; [destruct P4 as [M|M]; [right; left| right; right]; exact M|].
             split; [destruct P4 as [M|M]; [right; right| right; left]; exact M|]. split; assumption. }
    split; [right; exact P7|].
    split; [exact P9|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
    split; [exact Pisr|]. split; [exact POBY|]. split; [exact RWS| exact BK].
Qed.

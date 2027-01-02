(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the new auxv table). *)
(* Modified by Theorem Labs, 2026-11: its comments call the build cluster by its name. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.openssl.ct.lib.CtLib Require Import ImageCt.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.openssl.ct.lib.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv Image.
From OSSVerify.Proofs.openssl.ct.lib.Spec Require Import StrFun.
From OSSVerify.Proofs.openssl.ct.lib.P Require Import Str_tac InitMem Startup_glue Rnd.
From OSSVerify.Proofs.openssl.ct.lib.CtP Require Import F_memset F_memcpy Startup_B Startup_A.
From OSSVerify.openssl.ct.images Require Import Plain.
From OSSVerify.Proofs.openssl.ct.lib.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.  (* [comment removed for export] *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
(* [comment removed for export] *)
Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.
(* [comment removed for export] *)
Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call ctpsegs m mm MU WM end end.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Import ListNotations.
Open Scope bv_scope.
Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.  (* [comment removed for export] *)
(* [comment removed for export] *)
Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].

Notation ctpsegs := ImageCt.ctpsegs.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section InitLibc.
  Variables (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (E : Z) (eps : list word) (R : Z) (g : word) (uid hw : word)
            (rseq : bool) (ehdr l1is l1ig l1ds l1dg l2s l2g l3s l3g msz entry gid efn : word)
            (P : Z) (s : list byte)
            (pn0 pnf0 hw0 env0 : word) (gjunk : list byte).
  Notation W := [(bv_unsigned sp - 448, bv_unsigned sp); (RENVIRON, 0x2ed620); (0x2ed620, 0x30d728);
                 (RGUARD, 0x30d730); (RPROGNAME, 0x30d978); (RLIBC, 0x30d9e8)]%Z.
  Notation AUXV := (E + 8 * (Z.of_nat (length eps) + 1))%Z.
  Notation AUXW := (auxvP rseq ehdr l1is l1ig l1ds l1dg l2s l2g l3s l3g msz hw entry uid gid (Z_to_bv 64 R) efn).

  Definition init_libc_post : Z -> machine_state -> Prop :=
    fun t ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' pg m',
    ms' = MS (mkR ra sp gp (Z_to_bv 64 RTP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom ctpsegs)
    /\ munch W m m' /\ wmono ctpsegs m m' /\ mem_inv ctpsegs m'
    /\ stk ctpsegs m' lo (bv_unsigned sp)
    /\ rw_cells ctpsegs m' RTD (rtd_cells (Z_to_bv 64 RTD) (Z_to_bv 64 RTD) (Z_to_bv 64 RTD) z64 (Z_to_bv 64 t) z64 (Z_to_bv 64 2)
                                (Z_to_bv 64 0x2ed698) (Z_to_bv 64 0x30d9b0) (guard_of g) (Z_to_bv 64 0x2ed6f8) z64)
    /\ rw_cells ctpsegs m' RLIBC (libc_cells (Z_to_bv 8 1) (Z_to_bv 64 AUXV) (Z_to_bv 64 224) (Z_to_bv 64 8) (Z_to_bv 64 4096))
    /\ rw_cells ctpsegs m' RTLL [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 8); C8 z64]
    /\ rw_cells ctpsegs m' RSYSINFO [C8 z64]
    /\ rw_cells ctpsegs m' RPROGNAME [C8 pg; C8 (Z_to_bv 64 P)]
    /\ rw_cells ctpsegs m' RHWCAP [C8 hw]
    /\ rw_cells ctpsegs m' RENVIRON [C8 (Z_to_bv 64 E)]
    /\ rw_cells ctpsegs m' RDEFSTACK [C4 (Z_to_bv 64 0x20000)]
    /\ rw_cells ctpsegs m' RGUARD [C8 (guard_of g)]
    /\ rw_cells ctpsegs m' RGOT3 [C8 (Z_to_bv 64 RENVIRON); C8 (Z_to_bv 64 0x30d970); C8 (Z_to_bv 64 RPROGNAME)]
    /\ rw_cells ctpsegs m' RGOT_SSP [C8 (Z_to_bv 64 RGUARD)]
    /\ rw_cells ctpsegs m' RGOT_DYNAMIC [C8 z64]
    /\ bytes_at ctpsegs m' E (u64s eps ++ le8 z64 ++ u64s (AUXW))
    /\ bytes_at ctpsegs m' P (s ++ [Z_to_bv 8 0])
    /\ bytes_at ctpsegs m' R (le8 g)
    /\ (0 < t < 4194304)%Z.

  Hypothesis EPS : Forall (fun w : word => bv_unsigned w <> 0%Z) eps.
  Hypothesis NONUL : Forall (fun b : byte => bv_unsigned b <> 0%Z) s.
  Hypothesis LO : (lo <= bv_unsigned sp - 448)%Z.
  Hypothesis LOLO : (0x30f000 <= lo)%Z.
  Hypothesis SPE : (bv_unsigned sp <= E)%Z.
  Hypothesis SPP : (bv_unsigned sp <= P)%Z.
  Hypothesis SPR : (bv_unsigned sp <= R)%Z.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Definition pn_post (x5 x6 x7 x9 x11 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m0 : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists pg m',
    ms' = MS (mkR (Z_to_bv 64 0x26ca64) (Z_to_bv 64 (bv_unsigned sp + -384)) gp x11 (* [comment removed for export] *) x5 x6 x7
                  (Z_to_bv 64 P) x9 (Z_to_bv 64 RPROGNAME) (Z_to_bv 64 (P + Z.of_nat (length s) + 1)) (Z_to_bv 64 47) z64 x14 x15 x16 x17
                  (Z_to_bv 64 RLIBC) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
             F (Z_to_bv 64 0x26cb40) fc None m' (seg_rom ctpsegs)
    /\ munch [(RPROGNAME, 0x30d970)]%Z m0 m' /\ wmono ctpsegs m0 m' /\ mem_inv ctpsegs m'
    /\ rw_cells ctpsegs m' RPROGNAME [C8 pg; C8 (Z_to_bv 64 P)].

  Lemma pn_loop : forall (k : nat) (j : Z) (m0 mm : word -> option byte) x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x28 x29 x30 x31 pg,
    (Z.of_nat k = Z.of_nat (length s) + 1 - j)%Z -> (1 <= j)%Z ->
    munch [(RPROGNAME, 0x30d970)]%Z m0 mm -> wmono ctpsegs m0 mm -> mem_inv ctpsegs mm ->
    bytes_at ctpsegs mm P (s ++ [Z_to_bv 8 0]) ->
    rw_cells ctpsegs mm RPROGNAME [C8 pg; C8 (Z_to_bv 64 P)] ->
    evt ctpsegs (pn_post x5 x6 x7 x9 x11 x14 x15 x16 x17 x28 x29 x30 x31 m0)
      (MS (mkR (Z_to_bv 64 0x26ca64) (Z_to_bv 64 (bv_unsigned sp + -384)) gp x11 x5 x6 x7
               (Z_to_bv 64 P) x9 (Z_to_bv 64 RPROGNAME) (Z_to_bv 64 (P + j)) (Z_to_bv 64 47) x13 x14 x15 x16 x17
               (Z_to_bv 64 RLIBC) s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 0x26cb34) fc None mm (seg_rom ctpsegs)).
  Proof.
    induction k as [|k IH]; intros j m0 mm x5 x6 x7 x9 x11 x13 x14 x15 x16 x17 x28 x29 x30 x31 pg Hk Hj MU WM MI STR G2.
    - pose proof (bytes_at_bound _ _ _ _ STR) as BB. rewrite app_length in BB. cbn [length] in BB.
      assert (Hn : nth_error (s ++ [Z_to_bv 8 0]) (Z.to_nat (j - 1)) = Some (Z_to_bv 8 0)).
      { rewrite nth_error_app2 by lia. replace (Z.to_nat (j - 1) - length s)%nat with 0%nat by lia. reflexivity. }
      pose proof (u8ro_read ctpsegs mm P _ (j - 1) _ (Z_to_bv 64 (P + j + -1)) STR Hn ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
      zstep. clear RD. zstep. if_false. zstep. if_false.
      replace (Z_to_bv 64 (P + j)) with (Z_to_bv 64 (P + Z.of_nat (length s) + 1)) by (f_equal; lia).
      unfold pn_post. finish2. all: eassumption.
    - pose proof (bytes_at_bound _ _ _ _ STR) as BB. rewrite app_length in BB. cbn [length] in BB.
      destruct (nth_error s (Z.to_nat (j - 1))) as [b|] eqn:Hb; [| apply nth_error_None in Hb; lia].
      assert (Hn : nth_error (s ++ [Z_to_bv 8 0]) (Z.to_nat (j - 1)) = Some b) by (rewrite nth_error_app1 by lia; exact Hb).
      pose proof (proj1 (Forall_forall _ _) NONUL b (nth_error_In _ _ Hb)) as NZb. cbn in NZb.
      pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. cbn in Rb.
      pose proof (u8ro_read ctpsegs mm P _ (j - 1) _ (Z_to_bv 64 (P + j + -1)) STR Hn ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
      zstep. clear RD. zstep. if_cases K.
      + (* [comment removed for export] *) lstep. zstep.
        replace (P + j + 1)%Z with (P + (j + 1))%Z by lia.
        eapply (IH (j + 1)%Z); try eassumption; lia.
      + zstep. if_cases K0; zify_cond K0; [| exfalso; lia]. zstep.
        replace (P + j + 1)%Z with (P + (j + 1))%Z by lia.
        eapply (IH (j + 1)%Z); try eassumption; lia.
  Qed.

  (* [comment removed for export] *)
  Ltac scan_it AUXB vi ki :=
    lstep; if_false; ldaux AUXB vi; lstep; lstep;
    (try lazymatch goal with |- context [Z_to_bv 64 (bv_unsigned ?spv + -336 + ?c)] =>
      let off := eval vm_compute in (-336 + c)%Z in
      replace (Z_to_bv 64 (bv_unsigned spv + -336 + c)) with (Z_to_bv 64 (bv_unsigned spv + off)) by (f_equal; lia)
    end);
    (try lazymatch goal with |- context [Z_to_bv 64 (?c + (bv_unsigned ?spv + -336))] =>
      let off := eval vm_compute in (c + -336)%Z in
      replace (Z_to_bv 64 (c + (bv_unsigned spv + -336))) with (Z_to_bv 64 (bv_unsigned spv + off)) by (f_equal; lia)
    end);
    lstep; lstep; ldaux AUXB ki; lstep; astep.
  (* An auxv type at or above AUX_CNT (38) is SKIPPED by the binary: the bltu at
     0x26caac branches back to the next load instead of falling through to the
     compare-and-store path.  ct's table puts NINE such types -- 40..47 and 51, the
     cache descriptors and AT_MINSIGSTKSZ -- at word indices 2..18, which is why a
     uniform [scan_it] walk dies at its SECOND iteration however long it is.
     Donor: openssl/bndiv P/Startup_C.v:173-175, whose own back-edge is 0x26b014.
     ct's 0x26caac is MEASURED, not guessed: every address these two files share is
     offset by exactly 0x1A98 -- Startup_B 0x26afd8/0x26afe4/0x26b648 against
     0x26ca70/0x26ca7c/0x26d0e0, and Startup_C 0x26afa0/0x26afcc/0x26b05c/0x26b09c/
     0x26b0a8 against 0x26ca38/0x26ca64/0x26caf4/0x26cb34/0x26cb40.  Eight pairs, one
     delta, and the ONLY bndiv address with no ct counterpart is 0x26b014 itself --
     the back-edge of the tactic ct was missing. *)
  Ltac scan_skip AUXB ki :=
    lstep; if_true; ldaux AUXB ki; steps_to 0x26caac%Z.

  Lemma init_libc_spec : forall tp a0 a1,
    stk ctpsegs m lo (bv_unsigned sp) ->
    bytes_at ctpsegs m E (u64s eps ++ le8 z64 ++ u64s (AUXW)) ->
    bytes_at ctpsegs m P (s ++ [Z_to_bv 8 0]) ->
    bytes_at ctpsegs m R (le8 g) ->
    rw_cells ctpsegs m RPROGNAME [C8 pn0; C8 pnf0] ->
    rw_cells ctpsegs m RHWCAP [C8 hw0] ->
    rw_cells ctpsegs m RENVIRON [C8 env0] ->
    rw_cells ctpsegs m RSYSINFO [C8 z64] ->
    rw_cells ctpsegs m RLIBC (libc_cells (Z_to_bv 8 0) z64 z64 z64 z64) ->
    rw_cells ctpsegs m RTD (td_cells z64 z64 z64 z64 z64 z64 z64 z64 z64 z64 z64) ->
    rw_cells ctpsegs m RTLL [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64] ->
    rw_cells ctpsegs m RDEFSTACK [C4 (Z_to_bv 64 0x20000)] ->
    rw_cells ctpsegs m RGUARD [CB 8 gjunk] ->
    rw_cells ctpsegs m RGOT3 [C8 (Z_to_bv 64 RENVIRON); C8 (Z_to_bv 64 0x30d970); C8 (Z_to_bv 64 RPROGNAME)] ->
    rw_cells ctpsegs m RGOT_SSP [C8 (Z_to_bv 64 RGUARD)] ->
    rw_cells ctpsegs m RGOT_DYNAMIC [C8 z64] ->
    mem_inv ctpsegs m ->
    a0 = Z_to_bv 64 E -> a1 = Z_to_bv 64 P ->
    impl ctpsegs (at_node ctpsegs) (enode NSetTid dec_set_tid) (epost init_libc_post)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x26ca38) fc None m (seg_rom ctpsegs)).
  Proof.
    intros tp a0 a1 ST ENV STR RND G2 HW ENVC SI LC TDC MT DS GU GOT3 GG GD MI -> ->.
    unfold init_libc_post. destruct rseq; cbn [auxvP app] in ENV |- *.
    - unfold td_cells, libc_cells in *.
      pose proof (munch_refl W m) as MU. pose proof (wmono_refl ctpsegs m) as WM.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      pose proof (bytes_at_bound _ _ _ _ ENV) as EB. rewrite !app_length, !u64s_length, length_le8 in EB. cbn [length] in EB.
      pose proof (bytes_at_bound _ _ _ _ STR) as PB. rewrite app_length in PB. cbn [length] in PB.
      pose proof (bytes_at_bound _ _ _ _ RND) as RB. rewrite length_le8 in RB.
      iprefix.
      carve_frame 384%nat ST.
      zidle_begin sp 384%Z MUz WMz.
      do 9 lstep.
      zidle_end MUz WMz.
      do 1 lstep.
      (* [comment removed for export] *)
      apply (rw_cells_split_CB ctpsegs _ _ [] 352 _ _ [48; 304]%nat) in FR; [|reflexivity]. cbn [mk_CB_cells app] in FR.
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in FR. destruct FR as [FRlo FR]. cbn [cells_size csize Nat.add] in FR.
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in FR. destruct FR as [AUX FRhi]. cbn [cells_size csize Nat.add] in FRhi.
      change (Z.of_nat 48) with 48%Z in *. change (Z.of_nat 304) with 304%Z in *.
      replace (bv_unsigned sp + -384 + 48)%Z with (bv_unsigned sp + -336)%Z in AUX by lia.
      replace (bv_unsigned sp + -384 + 48 + 304)%Z with (bv_unsigned sp + -32)%Z in FRhi by lia.
      lstep. call (memset_specZ (bv_unsigned sp + -336) 304 0); [exact AUX | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
      rename POST into AUX. change (Z.to_nat 304) with 304%nat in AUX. try rename MI0 into MI.
      apply (rw_cells_recast ctpsegs _ _ _ (repeat (C8 z64) 38)) in AUX;
        [| cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity]. cbn [repeat] in AUX.
      (* [comment removed for export] *)
      lstep. lstep. lstep.
      eapply (envp_count_loop eps); [exact EPS | exact ENV |].
      (* [comment removed for export] *)
      lstep. lstep. lstep.
      pose proof ENV as AUXB. apply bytes_at_app in AUXB. destruct AUXB as [_ AUXB].
      apply bytes_at_app in AUXB. destruct AUXB as [_ AUXB]. rewrite u64s_length, length_le8 in AUXB.
      replace (E + Z.of_nat (8 * length eps) + Z.of_nat 8)%Z with AUXV in AUXB by lia.
      ldaux AUXB 0%nat. lstep. if_false. lstep. lstep. lstep. lstep.
      (* [comment removed for export] *)
      (* THE WALK, in the binary's own three phases.  auxvP (CtP/Startup_B.v:155) lays
         24 fixed-key pairs at even words 0..46, then AT_RANDOM (25) at 48, AT_EXECFN
         (31) at 50, then the two rseq pairs WHEN kb_rseq is set, then AT_NULL -- so the
         terminator's KEY is word 56 and the walk is 28 pairs.  Keys 40..47 and 51 are
         at or above AUX_CNT and take the skip path, so phase 2 is [scan_skip], not
         [scan_it]; a uniform [scan_it] walk of the right LENGTH still dies at its
         second iteration, which is what a build-cluster round measured at
         :243 chars 32-56 with the corrected length already in the source.
         Shape ported per hunk from openssl/bndiv P/Startup_C.v:235-242 (floor to that
         file is 119 lines, so hunks and not a file port). *)
      scan_it AUXB 1%nat 2%nat.
      scan_skip AUXB 4%nat. scan_skip AUXB 6%nat. scan_skip AUXB 8%nat. scan_skip AUXB 10%nat. scan_skip AUXB 12%nat.
      scan_skip AUXB 14%nat. scan_skip AUXB 16%nat. scan_skip AUXB 18%nat. scan_skip AUXB 20%nat.
      scan_it AUXB 21%nat 22%nat. scan_it AUXB 23%nat 24%nat. scan_it AUXB 25%nat 26%nat. scan_it AUXB 27%nat 28%nat.
      scan_it AUXB 29%nat 30%nat. scan_it AUXB 31%nat 32%nat. scan_it AUXB 33%nat 34%nat. scan_it AUXB 35%nat 36%nat.
      scan_it AUXB 37%nat 38%nat. scan_it AUXB 39%nat 40%nat. scan_it AUXB 41%nat 42%nat. scan_it AUXB 43%nat 44%nat.
      scan_it AUXB 45%nat 46%nat. scan_it AUXB 47%nat 48%nat. scan_it AUXB 49%nat 50%nat. scan_it AUXB 51%nat 52%nat.
      scan_it AUXB 53%nat 54%nat. scan_it AUXB 55%nat 56%nat.
      (* [comment removed for export] *)
      steps_to 0x26caf4%Z.
      astep. if_cases K; zify_cond K; [|exfalso; lia]. clear K.
      astep. if_cases K; zify_cond K; [|exfalso; lia]. clear K.
      (* [comment removed for export] *)
      steps_to 0x26cb34%Z.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (pn_loop (length s) 1 mm mm); [lia | lia | apply munch_refl | apply wmono_refl | exact MI | exact STR | exact G2 | ] end.
      rename POST into G2. try rename MI0 into MI.
      (* [comment removed for export] *)
      apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in AUX. destruct AUX as [AUXa AUX].
      apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in AUX. destruct AUX as [AUX3 AUXb].
      cbn [cells_size csize Nat.add] in AUX3, AUXb. change (Z.of_nat 24) with 24%Z in *.
      replace (bv_unsigned sp + -336 + 24)%Z with (bv_unsigned sp + -312)%Z in AUX3 by lia.
      replace (bv_unsigned sp + -336 + 24 + 24)%Z with (bv_unsigned sp + -288)%Z in AUXb by lia.
      lstep. lstep.
      name_sp sp (-384)%Z. name_sp sp (-336)%Z.
      icallk (init_tls_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 lo z64 (Z_to_bv 64 4096) (Z_to_bv 64 AUXV)).
      all: lazymatch goal with
           | |- forall _, _ => ipost ctpsegs; unname_sp; unname_sp
           | |- _ => unname_sp; unname_sp;
                     first [ hyp_by_addr | reflexivity | lia
                           | lazymatch goal with |- rw_cells _ _ (?b + -336 + 24)%Z _ =>
                               replace (b + -336 + 24)%Z with (b + -312)%Z by lia; hyp_by_addr end ]
           end.
      rename PC into ST. unfold td_cells, libc_cells in *.
      (* [comment removed for export] *)
      lstep. lstep.
      call_sp (init_ssp_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo R g).
      all: lazymatch goal with
           | |- evt _ _ _ => idtac
           | |- ?g => first [ hyp_by_addr | reflexivity | lia ]
           end.
      match goal with H : stk _ _ _ _ |- _ => rename H into ST end.
      (* [comment removed for export] *)
      do 3 lstep. if_false. lstep. lstep. lstep. if_false. lstep. lstep. if_true.
      do 5 lstep.
      join2 FRlo AUXa. join2 FRlo AUX3. join2 FRlo AUXb. join2 FRlo FRhi.
      release_frame FRlo ST (bv_unsigned sp).
      lstep.
      unfold init_libc_post, td_cells, rtd_cells, libc_cells in *. sys_finish; try lia.
      all: hyp_by_addr.
    - unfold td_cells, libc_cells in *.
      pose proof (munch_refl W m) as MU. pose proof (wmono_refl ctpsegs m) as WM.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
      pose proof (bytes_at_bound _ _ _ _ ENV) as EB. rewrite !app_length, !u64s_length, length_le8 in EB. cbn [length] in EB.
      pose proof (bytes_at_bound _ _ _ _ STR) as PB. rewrite app_length in PB. cbn [length] in PB.
      pose proof (bytes_at_bound _ _ _ _ RND) as RB. rewrite length_le8 in RB.
      iprefix.
      carve_frame 384%nat ST.
      zidle_begin sp 384%Z MUz WMz.
      do 9 lstep.
      zidle_end MUz WMz.
      do 1 lstep.
      (* [comment removed for export] *)
      apply (rw_cells_split_CB ctpsegs _ _ [] 352 _ _ [48; 304]%nat) in FR; [|reflexivity]. cbn [mk_CB_cells app] in FR.
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in FR. destruct FR as [FRlo FR]. cbn [cells_size csize Nat.add] in FR.
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in FR. destruct FR as [AUX FRhi]. cbn [cells_size csize Nat.add] in FRhi.
      change (Z.of_nat 48) with 48%Z in *. change (Z.of_nat 304) with 304%Z in *.
      replace (bv_unsigned sp + -384 + 48)%Z with (bv_unsigned sp + -336)%Z in AUX by lia.
      replace (bv_unsigned sp + -384 + 48 + 304)%Z with (bv_unsigned sp + -32)%Z in FRhi by lia.
      lstep. call (memset_specZ (bv_unsigned sp + -336) 304 0); [exact AUX | exact MI | reflexivity | reflexivity | reflexivity | lia | lia | lia |].
      rename POST into AUX. change (Z.to_nat 304) with 304%nat in AUX. try rename MI0 into MI.
      apply (rw_cells_recast ctpsegs _ _ _ (repeat (C8 z64) 38)) in AUX;
        [| cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity]. cbn [repeat] in AUX.
      (* [comment removed for export] *)
      lstep. lstep. lstep.
      eapply (envp_count_loop eps); [exact EPS | exact ENV |].
      (* [comment removed for export] *)
      lstep. lstep. lstep.
      pose proof ENV as AUXB. apply bytes_at_app in AUXB. destruct AUXB as [_ AUXB].
      apply bytes_at_app in AUXB. destruct AUXB as [_ AUXB]. rewrite u64s_length, length_le8 in AUXB.
      replace (E + Z.of_nat (8 * length eps) + Z.of_nat 8)%Z with AUXV in AUXB by lia.
      ldaux AUXB 0%nat. lstep. if_false. lstep. lstep. lstep. lstep.
      (* [comment removed for export] *)
      (* THE WALK, in the binary's own three phases.  auxvP (CtP/Startup_B.v:155) lays
         24 fixed-key pairs at even words 0..46, then AT_RANDOM (25) at 48, AT_EXECFN
         (31) at 50, then the two rseq pairs WHEN kb_rseq is set, then AT_NULL -- so the
         terminator's KEY is word 52 and the walk is 26 pairs.  Keys 40..47 and 51 are
         at or above AUX_CNT and take the skip path, so phase 2 is [scan_skip], not
         [scan_it]; a uniform [scan_it] walk of the right LENGTH still dies at its
         second iteration, which is what a build-cluster round measured at
         :243 chars 32-56 with the corrected length already in the source.
         Shape ported per hunk from openssl/bndiv P/Startup_C.v:235-242 (floor to that
         file is 119 lines, so hunks and not a file port). *)
      scan_it AUXB 1%nat 2%nat.
      scan_skip AUXB 4%nat. scan_skip AUXB 6%nat. scan_skip AUXB 8%nat. scan_skip AUXB 10%nat. scan_skip AUXB 12%nat.
      scan_skip AUXB 14%nat. scan_skip AUXB 16%nat. scan_skip AUXB 18%nat. scan_skip AUXB 20%nat.
      scan_it AUXB 21%nat 22%nat. scan_it AUXB 23%nat 24%nat. scan_it AUXB 25%nat 26%nat. scan_it AUXB 27%nat 28%nat.
      scan_it AUXB 29%nat 30%nat. scan_it AUXB 31%nat 32%nat. scan_it AUXB 33%nat 34%nat. scan_it AUXB 35%nat 36%nat.
      scan_it AUXB 37%nat 38%nat. scan_it AUXB 39%nat 40%nat. scan_it AUXB 41%nat 42%nat. scan_it AUXB 43%nat 44%nat.
      scan_it AUXB 45%nat 46%nat. scan_it AUXB 47%nat 48%nat. scan_it AUXB 49%nat 50%nat. scan_it AUXB 51%nat 52%nat.
      (* [comment removed for export] *)
      steps_to 0x26caf4%Z.
      astep. if_cases K; zify_cond K; [|exfalso; lia]. clear K.
      astep. if_cases K; zify_cond K; [|exfalso; lia]. clear K.
      (* [comment removed for export] *)
      steps_to 0x26cb34%Z.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (pn_loop (length s) 1 mm mm); [lia | lia | apply munch_refl | apply wmono_refl | exact MI | exact STR | exact G2 | ] end.
      rename POST into G2. try rename MI0 into MI.
      (* [comment removed for export] *)
      apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in AUX. destruct AUX as [AUXa AUX].
      apply (proj1 (rw_cells_app _ _ _ [_;_;_] _)) in AUX. destruct AUX as [AUX3 AUXb].
      cbn [cells_size csize Nat.add] in AUX3, AUXb. change (Z.of_nat 24) with 24%Z in *.
      replace (bv_unsigned sp + -336 + 24)%Z with (bv_unsigned sp + -312)%Z in AUX3 by lia.
      replace (bv_unsigned sp + -336 + 24 + 24)%Z with (bv_unsigned sp + -288)%Z in AUXb by lia.
      lstep. lstep.
      name_sp sp (-384)%Z. name_sp sp (-336)%Z.
      icallk (init_tls_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 lo z64 (Z_to_bv 64 4096) (Z_to_bv 64 AUXV)).
      all: lazymatch goal with
           | |- forall _, _ => ipost ctpsegs; unname_sp; unname_sp
           | |- _ => unname_sp; unname_sp;
                     first [ hyp_by_addr | reflexivity | lia
                           | lazymatch goal with |- rw_cells _ _ (?b + -336 + 24)%Z _ =>
                               replace (b + -336 + 24)%Z with (b + -312)%Z by lia; hyp_by_addr end ]
           end.
      rename PC into ST. unfold td_cells, libc_cells in *.
      (* [comment removed for export] *)
      lstep. lstep.
      call_sp (init_ssp_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo R g).
      all: lazymatch goal with
           | |- evt _ _ _ => idtac
           | |- ?g => first [ hyp_by_addr | reflexivity | lia ]
           end.
      match goal with H : stk _ _ _ _ |- _ => rename H into ST end.
      (* [comment removed for export] *)
      do 3 lstep. if_false. lstep. lstep. lstep. if_false. lstep. lstep. if_true.
      do 5 lstep.
      join2 FRlo AUXa. join2 FRlo AUX3. join2 FRlo AUXb. join2 FRlo FRhi.
      release_frame FRlo ST (bv_unsigned sp).
      lstep.
      unfold init_libc_post, td_cells, rtd_cells, libc_cells in *. sys_finish; try lia.
      all: hyp_by_addr.
  Qed.
End InitLibc.

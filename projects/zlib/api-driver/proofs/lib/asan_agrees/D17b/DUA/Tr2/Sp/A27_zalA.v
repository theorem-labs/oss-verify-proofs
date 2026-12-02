(*                      (api r2         , ASan pin         , lps         ): ARM 27 [op_mutate] of the r2 ASan target_run:
   THE MACHINE SEGMENTS FROM THE FIFTH READ TO THE COPY's __asan_memcpy: the offset and the new size, the two caps, THE
   INLINED dsl_zalloc(newn) (a node of newn + 16 bytes: the size is a VARIABLE, in s4; the node in s6), contract-free,
   over       's ASegKitA (     ). Port of the 11-15         D17b/DUA/Sp/A27_zalA (      ) to the r2 ASan code (my
   dis/asan_target_run.dis). The r2 roles: n in s5 (11-15 s8), mode in a6 (11-15 s9), off in a3, newn in a2, the
   node size bt in s4 (11-15 s5), the node in s6 (11-15 s9; s6 held SHB, which the link reloads from the frame word
   456, 11-15 512), lm in s8 (11-15 s6), src in s2 (11-15 s3), V in s10; frame words: kind 176, the scratch run
   136 .. 176 (136 = l16's high byte << 8, 144 = its low byte, 152 = off, 160 = newn, 168 = the mask), &V.arena 496
   (11-15 472).
     a27o_s5    + 0x3934 .. + 0x395c: o16 = (b1 << 8) | b0 ; off = o16 % n ; mode 1: newn = off or 1 | else: n over
                65536 -> the way out + 0x5658 ; newn = n
     a27o_cap1  + 0x395c: [176] := kind ; s4 = newn + 16 ; the live cap (V.live + newn + 16 over 4 MiB -> the way
                out) | + 0x3978
     a27o_cap2  + 0x3978: the five scratch words ; a0 = s4 ; jal tramp_alloc_raw_malloc
     a27o_mal   back from the malloc (a0 = p): p == NULL -> the way out | s6 = p ; __asan_memset(p, 0, s4)
     a27o_link  back from the memset: the node's header behind its two shadow checks, [p] = V.arena, [p + 8] = bt,
                lm = l16 % n into s8 and lm + 1 into the frame word 144, V.arena = p, V.live += bt, s6 = p + 16 ;
                __asan_memcpy(p + 16, src, newn) with s4 = newn
   Every proof here ends in Qed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASegKitA A27_pcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit (a shared text) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte). Local Notation wz z := (Z_to_bv 64 z).

(** the copy's size: mode 1 (truncate) keeps off bytes (1 when off = 0), the other modes all n *)
Definition newn27 (mode off n : Z) : Z := if mode =? 1 then (if off =? 0 then 1 else off) else n.

Section Zal27.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                    (* target_run's frame base, V *)

  (* mkR's order: ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6 ; r2 ASan: s6 (22) = SHB, s10 (26) = V *)

  (** [a27o_s5]: + 0x3934 (a1 = b0, a3 = b1 << 8, a4 = 1, s5 = n, a6 = mode): a3 = off = (b1 * 256 + b0) mod n ;
      mode 1: a2 = newn = off + (off == 0) | else n over 65536 -> the way out ; a2 = newn = n ; + 0x395c *)
  Lemma a27o_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (b0 b1 n mode : Z)
      (y1 x3 x4 x5 x6 x7 x8 x10 x12 x15 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 < n < 2 ^ 64 -> 0 <= mode <= 2 ->
    (mode <> 1 -> 65536 < n -> forall y10 y11 y12 y13 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 y12 y13 (wz 1) x15 (wz mode) x17
                                 x18 x19 x20 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_X) fc None m (seg_rom psegs))) ->
    (newn27 mode ((b1 * 256 + b0) mod n) n <= 65536 -> forall y10 y11 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11
                                 (wz (newn27 mode ((b1 * 256 + b0) mod n) n)) (wz ((b1 * 256 + b0) mod n))
                                 (wz 1) x15 (wz mode) x17
                                 x18 x19 x20 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_CAP) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz b0) x12 (wz (b1 * 256)) (wz 1) x15 (wz mode) x17
                              x18 x19 x20 (wz n) x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_K6) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros B0R B1R NR MR KX KC. unfold A27_K6, A27_X, A27_CAP in *.
    (* or a1,a3,a1 ; remu a3,a1,s5 *)
    zstep. rewrite (lor_shl8S b1 b0) by lia. zstep. rewrite remu_litS by lia.
    pose proof (Z.mod_pos_bound (b1 * 256 + b0) n ltac:(lia)) as OFR.
    pose proof (Z.mod_le (b1 * 256 + b0) n ltac:(lia) ltac:(lia)) as OFL.
    set (off := (b1 * 256 + b0) mod n) in *. clearbody off.
    (* bne a6,a4 *)
    zstep.
    destruct (Z.eq_dec mode 1) as [M1|M1].
    - subst mode. brF_f G0. try clear G0.
      (* seqz a0,a3 ; add a2,a3,a0 ; j + 0x395c *)
      zstep. zstep.
      replace (off + Z.b2z (off <? 1)) with (newn27 1 off n)
        by (unfold newn27; cbn [Z.eqb Pos.eqb];
            destruct (Z.eqb_spec off 0); destruct (Z.ltb_spec off 1); cbn [Z.b2z]; lia).
      zstep.
      eapply KC. unfold newn27. cbn [Z.eqb Pos.eqb]. destruct (Z.eqb_spec off 0); lia.
    - brF_t G0. try clear G0.
      (* lui a0,0x10 ; mv a2,s5 ; bgeu a0,s5 *)
      zstep. zstep. zstep.
      destruct (Z_lt_le_dec 65536 n) as [NB|NB].
      + brF_f G1. try clear G1.
        (* j + 0x5658 *)
        zstep. eapply KX; assumption.
      + brF_t G1. try clear G1.
        assert (EN : newn27 mode off n = n)
          by (unfold newn27; replace (mode =? 1) with false by (symmetry; apply Z.eqb_neq; exact M1); reflexivity).
        rewrite EN in KC. eapply KC. exact NB.
  Qed.

  (** [a27o_cap1]: + 0x395c (a2 = newn, s4 = kind): [176] := kind ; a0 = V.live ; s4 = newn + 16 ; V.live + s4 over
      4 MiB -> the way out | + 0x3978 *)
  Lemma a27o_cap1 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (newn used : Z) (w176 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= newn <= 65536 -> 0 <= used < 2 ^ 62 ->
    0 <= vA -> vA + 648 <= 2 ^ 47 -> (S1 + 704 <= vA \/ vA + 648 <= S1) -> mem_inv psegs m ->
    rw_cells psegs m (vA + 184) [C8 (wz used)] -> rw_cells psegs m (S1 + 176) [C8 w176] ->
    rng RNG (vA + 184) 8 -> rng RNG (S1 + 176) 8 ->
    (4194304 < used + (newn + 16) -> forall m',
       munch [(S1 + 176, S1 + 184)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 176) [C8 x20] ->
       forall y10 y11 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 (wz newn) x13 x14 x15 x16 x17
                                 x18 x19 (wz (newn + 16)) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_X) fc None m' (seg_rom psegs))) ->
    (used + (newn + 16) <= 4194304 -> forall m',
       munch [(S1 + 176, S1 + 184)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 176) [C8 x20] ->
       forall y10 y11 : word,
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 (wz newn) x13 x14 x15 x16 x17
                                 x18 x19 (wz (newn + 16)) x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_CAP2) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 (wz newn) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_CAP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H NWR UR VA0 VA1 SVD MI CU C176 RU R176 KX KC.
    unfold A27_CAP, A27_X, A27_CAP2 in *.
    pose proof (munch_refl [(S1 + 176, S1 + 184)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd s4,176(s1) ; ld a0,184(s10) ; add s4,a2,16 ; add a0,a0,s4 ; lui a1,0x400 ; bgeu a1,a0 *)
    do 6 zstep.
    destruct (Z_le_dec (used + (newn + 16)) 4194304) as [LE|GT].
    - brF_t G2. try clear G2. eapply KC; eassumption.
    - brF_f G2. try clear G2.
      (* j + 0x5658 *)
      zstep. eapply KX; [lia| eassumption..].
  Qed.

  (** [a27o_cap2]: + 0x3978: [136] := t0, [144] := a7, [152] := a3, [160] := a2, [168] := a5 ; a0 = s4 ;
      jal tramp_alloc_raw_malloc *)
  Lemma a27o_cap2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (w136 w144 w152 w160 w168 : word)
      (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 704 <= 2 ^ 47 -> mem_inv psegs m ->
    rw_cells psegs m (S1 + 136) [C8 w136; C8 w144; C8 w152; C8 w160; C8 w168] -> rng RNG (S1 + 136) 40 ->
    (forall m', munch [(S1 + 136, S1 + 176)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S1 + 136) [C8 x5; C8 x17; C8 x13; C8 x12; C8 x15] ->
       evtF psegs RNG Q (MS (mkR (wz A27_RET_MAL) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x20 x11 x12 x13 x14
                                 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz A27_CAP2) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros S0 S1H MI C136 R136 K.
    unfold A27_CAP2, A27_RET_MAL in *.
    pose proof (munch_refl [(S1 + 136, S1 + 176)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* sd t0,136(s1) ; sd a7,144(s1) ; sd a3,152(s1) ; sd a2,160(s1) ; sd a5,168(s1) ; mv a0,s4 ;
       jal tramp_alloc_raw_malloc *)
    do 7 zstep.
    eapply K; eassumption.
  Qed.

  (** [a27o_mal]: back from the malloc (a0 = p): p == NULL -> the way out | s6 = p ; __asan_memset(p, 0, s4) *)
  Lemma a27o_mal : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p : Z)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= p < 2 ^ 64 ->
    (p = 0 ->
       evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz A27_X) fc None m (seg_rom psegs))) ->
    (p <> 0 ->
       evtF psegs RNG Q (MS (mkR (wz A27_RET_MSET) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) (wz 0) x20
                                 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz p) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memset) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz p) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A27_RET_MAL)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PR K0 K1. unfold A27_RET_MAL, A27_RET_MSET, A27_X in *.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x3994))) by (cbn; lia).
    (* bnez a0 *)
    zstep.
    destruct (Z.eq_dec p 0) as [P0|P1].
    - subst p. brF_f B0. try clear B0.
      (* j + 0x5658 *)
      zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      (* mv s6,a0 ; li a1,0 ; mv a2,s4 ; jal __asan_memset *)
      zstep. zstep. zstep. zstep. exact (K1 P1).
  Qed.

  (** [a27o_link]: back from the memset (s6 = p, s4 = bt = the node's size, s5 = n, s2 = src): the node's header
      behind its two shadow checks (the shadow base from the frame word 456 into a2), [p] = V.arena, [p + 8] = bt ;
      a2 / a3 = the frame words 144 / 136 (l16's low byte, its high byte << 8) ; s8 = lm = l16 % n ; [144] := lm + 1 ;
      V.arena = p ; V.live += bt ; s6 = p + 16 ; a0 = s6 ; a1 = src ; s4 = a2 = newn (the frame word 160) ;
      jal __asan_memcpy *)
  Lemma a27o_link : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (p bt used c0 c1 n newn : Z)
      (hd n0 n1 : word)
      (y1 x3 x4 x5 x6 x7 x8 y10 y11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    amem_rng p bt -> 16 <= bt < 2 ^ 32 -> 0 <= used < 2 ^ 62 -> 0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 < n < 2 ^ 64 ->
    0 <= newn < 2 ^ 64 ->
    2 ^ 32 <= S1 -> S1 + 704 <= 2 ^ 47 -> 0 <= vA -> vA + 648 <= 2 ^ 47 -> (vA + 648 <= S1 \/ S1 + 704 <= vA) ->
    mem_inv psegs m ->
    p + bt <= S1 ->
    u8ro psegs m (Z.shiftr p 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (p + 8) 3 + SHB) [Z_to_bv 8 0] ->
    rw_cells psegs m (S1 + 496) [C8 (wz (vA + 176))] -> rw_cells psegs m (S1 + 456) [C8 (wz SHB)] ->
    rw_cells psegs m (S1 + 136) [C8 (wz (c1 * 256)); C8 (wz c0)] -> rw_cells psegs m (S1 + 160) [C8 (wz newn)] ->
    rw_cells psegs m (vA + 176) [C8 hd] -> rw_cells psegs m (vA + 184) [C8 (wz used)] ->
    rw_cells psegs m p [C8 n0] -> rw_cells psegs m (p + 8) [C8 n1] ->
    (p + 16 <= vA + 176 \/ vA + 192 <= p) ->
    rng RNG (Z.shiftr p 3 + SHB) 1 -> rng RNG (Z.shiftr (p + 8) 3 + SHB) 1 ->
    rng RNG (S1 + 496) 8 -> rng RNG (S1 + 456) 8 -> rng RNG (S1 + 136) 16 -> rng RNG (S1 + 160) 8 ->
    rng RNG (vA + 176) 8 -> rng RNG (vA + 184) 8 -> rng RNG p 8 -> rng RNG (p + 8) 8 ->
    (forall m' : mem, munch [(p, p + 16); (vA + 176, vA + 192); (S1 + 144, S1 + 152)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' ->
       rw_cells psegs m' p [C8 hd] -> rw_cells psegs m' (p + 8) [C8 (wz bt)] ->
       rw_cells psegs m' (vA + 176) [C8 (wz p)] -> rw_cells psegs m' (vA + 184) [C8 (wz (used + bt))] ->
       rw_cells psegs m' (S1 + 136) [C8 (wz (c1 * 256)); C8 (wz ((c1 * 256 + c0) mod n + 1))] ->
       evtF psegs RNG Q (MS (mkR (wz A27_RET_MC) (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) (wz (p + 16)) x18 (wz newn)
                                 (wz (c1 * 256)) x14 x15 x16 x17 x18 x19 (wz newn) (wz n) (wz (p + 16))
                                 x23 (wz ((c1 * 256 + c0) mod n)) x25 (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrA.f___asan_memcpy) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR y1 (wz S1) x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz bt) (wz n) (wz p) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (ret_pc (wz A27_RET_MSET)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros AMP BTR UR C0R C1R NR NWR S0 S1H V0 VH VFR MI PS SH0 SH8 C496 C456 C136 C160 CV0 CV8 CP0 CP8 SEPV
           R0 R8 R496 R456 R136 R160 RV0 RV8 RP0 RP8 K.
    unfold A27_RET_MSET, A27_RET_MC in *.
    pose proof (blk_factsS p bt ltac:(lia) AMP) as (P0 & P1 & PSH).
    pose proof (PSH p ltac:(lia)) as (SA0 & SEP0). pose proof (PSH (p + 8) ltac:(lia)) as (SA8 & SEP8).
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (Z.mod_pos_bound (c1 * 256 + c0) n ltac:(lia)) as LMR.
    pose proof (Z.mod_le (c1 * 256 + c0) n ltac:(lia) ltac:(lia)) as LML.
    rewrite (ret_pc_even (addr! (AddrA.f_target_run + 0x39ac))) by (cbn; lia).
    pose proof (munch_refl [(p, p + 16); (vA + 176, vA + 192); (S1 + 144, S1 + 152)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* srl a0,s6,3 ; ld a2,456(s1) ; add a0,a0,a2 ; lbu a0,0(a0) ; beqz a0 *)
    zstep. zstep. zstep. sh1 SH0. zstep. zstep. brF_t0 B0.
    (* ld a0,496(s1) ; ld a1,0(a0) ; add a0,s6,8 ; sd a1,0(s6) *)
    zstep. zstep. zstep. zstep.
    (* srl a1,a0,3 ; add a1,a1,a2 ; lbu a1,0(a1) ; ld a2,144(s1) ; ld a3,136(s1) ; beqz a1: the read fact is taken at
       the memory after the store *)
    zstep. zstep. sh1 SH8. zstep. zstep. zstep. zstep. brF_t0 B1.
    (* sd s4,8(s6) ; ld a0,184(s10) ; or a1,a3,a2 ; remu s8,a1,s5 *)
    zstep. zstep. zstep. rewrite (lor_shl8S c1 c0) by lia. zstep. rewrite remu_litS by lia.
    (* add a1,s8,1 ; sd a1,144(s1) ; add a0,a0,s4 ; sd s6,176(s10) ; sd a0,184(s10) *)
    do 5 zstep.
    (* add s6,s6,16 ; mv a0,s6 ; mv a1,s2 ; ld s4,160(s1) ; mv a2,s4 ; jal __asan_memcpy *)
    do 6 zstep.
    eapply K; eassumption.
  Qed.
End Zal27.

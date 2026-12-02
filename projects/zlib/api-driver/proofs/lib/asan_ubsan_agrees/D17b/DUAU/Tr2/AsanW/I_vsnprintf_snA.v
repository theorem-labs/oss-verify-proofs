(*                           (                      the printf sub-chain              handed over       ;                  ):
   r2 BUILD and      SPEED FIX of             's corrected port          (not built in r2 before; first build 54.0 s u,
   release_frame 16.4 s u, Qed 4.9 s u). PROOFS ONLY: the 75 declarations' statements are unchanged (                  vs
                                                                   
   - r2 port fix: before `recell CKP` the check_printf flag cell's base is restated as
     `addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)` (same value): the stepper reads the flag at a numeral;
   - the frame's 2160-byte block split [2064 | 96] right after carve_frame: the walk writes only the top 96 bytes, and the
     stores into one CB 2160 cell sized it in unary nat (3.0 s of the Qed); the low 2064 bytes are hidden and carried ONCE to
     the epilogue by a munch_refl over what the walk and its callees write, then joined back;
   - release_frame's `cbn` of the 2160-byte size (16.4 s) replaced by a vm_compute size equation and stk_release;
   - `do 18 zs` one sentence per step; SEPDV / DAPP hidden (hideA) across the walk; VAA / DST cleared before the vsnprintf
     transport (it drops them);
   - Qed split: the epilogue assert's proof is the Section lemma icvsn_epi, stated over the proof context there (a Show dump;
                       image numerals written back as the kits' names / addr! forms, INT_MAX by name).
   Result (      round vp r12 over the same proof text, load 131): file 20.0 s u, slowest sentence 1.44 s u (the main Qed;
   icvsn_epi's Qed 0.32 s u). *)
(*                         (claim              , phase 3 VSN; RULING     names kept): r2 port of the 11-15        
   D17b/AsanW/I_vsnprintf_snA.v (replay-free) to D17b/DUA/Tr2/AsanW/I_vsnprintf_snA.v = relabel_a1 + repath_a1 (4 symbol + offset
   relabels) and, by meaning (                  +                    , map                                       ), the
   leftover literals by the names F_printf_iface's port gave them (           approved        the FILE window, buffer floor and printf
   prefix names; AddrAU.img_lo / AddrAU.img_hi are by meaning, reported to                  ): the printf prefix AddrAU.a_printf_core_3, image high AddrAU.img_hi (as the placed F_stdout_write states it in a statement) (Section hypothesis HD and one assert); in
   the epilogue's transport asserts the guard's .got cell addr! got_ssp (r2 AsanW/F_syscalls.got_ssp) and the guard
   AddrAU.d___stack_chk_guard; the register value in the epilogue assert AddrAU.d__ZN11__sanitizer21common_flags_dont_useE
   (the relabel's own symbol for that value); numerals INT_MAX and 2^31 kept (not addresses); Lib/AddrEval imported for addr!. *)
(* reloc14 eb31f70c4d4441bbc8cc3761871a42a8 *)
(* mmap-port ((d), printf on ASan): ASan's vsnprintf interceptor ___interceptor_vsnprintf ([a1115], frame 2160):
   TryAsanInitFromRtl, common_flags()->check_printf = 1, printf_common over the format and the va cells,
   REAL(vsnprintf) = musl's vsnprintf (AsanW/F_vsnprintf_snA), then the write check of [s, s + min(n, r + 1)) in all
   its paths (the quick test of two shadow words, the byte-exact test, __asan_region_is_poisoned), u2's
   I_printf_common.LS_* walk at this site. printf_common's contract (I_printf_commonG.pcg_stmt) is a section
   hypothesis. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr SysStep Image FP ITree Nodes Decode ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes PropExec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kit2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import Stdio_kitI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_syscalls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import ShadowTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_rip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import F_pop_arg F_printf_iface F_pop_argL F_printf_iface3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_sn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg F_snfileA F_sn_writeA F_vfprintf_snA F_tryinit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import I_printf_lib I_printf_commonG I_vfprintf_snA F_vsnprintf_snA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= acc_hint_shadow.

Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.

(** args_ok3 with a lower sp *)
Lemma arg_ok3_spw : forall Fp B BS D DS RNG m lo sp sp' ap w a,
  arg_ok3 Fp B BS D DS RNG m lo sp ap w a -> sp' <= sp -> arg_ok3 Fp B BS D DS RNG m lo sp' ap w a.
Proof.
  intros Fp B BS D DS RNG m lo sp sp' ap w a H Hsp. destruct a as [s|i|u|d|i|u]; cbn in H |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4 & D5 & D6 & RG & RR). exists slack.
  repeat (split; [first [assumption | lia]|]). exact RR.
Qed.
Lemma args_ok3_spw : forall Fp B BS D DS RNG m lo sp sp' ap ws args,
  args_ok3 Fp B BS D DS RNG m lo sp ap ws args -> sp' <= sp -> args_ok3 Fp B BS D DS RNG m lo sp' ap ws args.
Proof.
  intros Fp B BS D DS RNG m lo sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H Hsp; [destruct ws; exact I|].
  cbn [args_ok3] in H |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2].
  split; [eapply arg_ok3_spw; eassumption | apply IH; assumption].
Qed.

(** the count PrintfL's pieces return stays at most INT_MAX *)
Ltac some_cases H :=
  repeat match type of H with
  | context [match ?e with Some _ => _ | None => _ end] => let E := fresh "E" in destruct e eqn:E; [|discriminate H]
  | context [if ?c then _ else _] => let E := fresh "E" in destruct c eqn:E; [try discriminate H|]
  end.
Lemma tail_pieces_le : forall cnt fl w p prefix body ps c',
  tail_pieces cnt fl w p prefix body = Some (ps, c') -> c' <= INT_MAX.
Proof.
  intros cnt fl w p prefix body ps c' H. unfold tail_pieces in H. cbv zeta in H.
  destruct (INT_MAX - zlength prefix <? Z.max p (zlength body)) eqn:E1; [discriminate|].
  destruct (INT_MAX - cnt <? Z.max w (zlength prefix + Z.max p (zlength body))) eqn:E2; [discriminate|].
  apply Z.ltb_ge in E2. some_cases H. inversion H; subst. lia.
Qed.
Lemma int_pieces_le : forall cnt fl w p xp argi prefix body ps c',
  int_pieces cnt fl w p xp argi prefix body = Some (ps, c') -> c' <= INT_MAX.
Proof.
  intros cnt fl w p xp argi prefix body ps c' H. unfold int_pieces in H.
  destruct (xp && (p <? 0))%bool; [discriminate|]. cbv zeta in H.
  destruct ((argi =? 0) && (p =? 0))%bool; eapply tail_pieces_le; exact H.
Qed.
Lemma conv_pieces_le : forall cnt d a ps c', conv_pieces cnt d a = Some (ps, c') -> c' <= INT_MAX.
Proof.
  intros cnt d a ps c' H. unfold conv_pieces in H. cbv zeta in H.
  destruct a; try discriminate H.
  - destruct (negb (d_ty d =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_PTR)); [discriminate|]. destruct ((d_p d <? 0) && (INT_MAX <=? zlength s))%bool; [discriminate|].
    eapply tail_pieces_le; exact H.
  - destruct (negb (d_ty d =? T_INT)); [discriminate|].
    repeat match type of H with context [let '(_, _) := ?e in _] => destruct e end.
    eapply int_pieces_le; exact H.
  - destruct (negb (d_ty d =? T_UINT)); [discriminate|].
    destruct (d_t d =? 117); [eapply int_pieces_le; exact H|]. eapply int_pieces_le; exact H.
  - destruct (negb ((d_ty d =? T_LONG) || (d_ty d =? T_LLONG)))%bool; [discriminate|].
    destruct (negb ((d_t d =? 100) || (d_t d =? 105)))%bool; [discriminate|].
    repeat match type of H with context [let '(_, _) := ?e in _] => destruct e end.
    eapply int_pieces_le; exact H.
  - destruct (negb ((d_ty d =? T_ULONG) || (d_ty d =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.T_ULLONG)))%bool; [discriminate|].
    destruct (d_t d =? 117); [eapply int_pieces_le; exact H|].
    destruct (negb ((d_t d =? 120) || (d_t d =? 88)))%bool; [discriminate|]. eapply int_pieces_le; exact H.
Qed.
Lemma printf_pieces_loop_le : forall fuel s args cnt ps r,
  cnt <= INT_MAX -> printf_pieces_loop fuel s args cnt = Some (ps, r) -> r <= INT_MAX.
Proof.
  induction fuel as [|fuel IH]; intros s args cnt ps r Hc H; cbn [printf_pieces_loop] in H; [discriminate|].
  destruct s as [|c s']; [discriminate|].
  destruct (c =? 0); [inversion H; subst; exact Hc|]. cbv zeta in H.
  destruct (skipn (Datatypes.length (lit_run (c :: s'))) (c :: s')) as [|c1 s2]; [discriminate|].
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate|].
  destruct (0 <? zlength (lit_run (c :: s'))).
  - destruct (INT_MAX - cnt <? zlength (lit_run (c :: s'))) eqn:E; [discriminate|]. apply Z.ltb_ge in E.
    destruct (printf_pieces_loop fuel (c1 :: s2) args (cnt + zlength (lit_run (c :: s')))) as [[ps' r']|] eqn:R; [|discriminate].
    inversion H; subst. eapply IH; [|exact R]. lia.
  - destruct (parse_dir s2) as [[d s3]|]; [|discriminate]. destruct args as [|a args']; [discriminate|].
    destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
    destruct (printf_pieces_loop fuel s3 args' cnt') as [[ps' r']|] eqn:R; [|discriminate].
    inversion H; subst. eapply IH; [|exact R]. eapply conv_pieces_le; exact C.
Qed.
Lemma printf_pieces_le : forall fmt args ps r, printf_pieces fmt args = Some (ps, r) -> r <= INT_MAX.
Proof. intros fmt args ps r H. eapply printf_pieces_loop_le; [|exact H]. unfold INT_MAX. lia. Qed.

(* ================================================================= *)
(** ** the write check of [D, D + L), 1 <= L <= n, from [a1115] (s1 = L, s2 = D, s3 = n, a0 = r) to the epilogue at
    [a1115]: L > 64 goes to __asan_region_is_poisoned; L <= 64 tests the two shadow words, then (if either is nonzero)
    the bytes. Every path ends with a0 = r and memory changed only below sp. *)
(* ================================================================= *)
Section WCHK.
  Variables (RNG : footprint) (gp tp : word) (F : bvmap 5 word) (fc : bv 32) (lo SPc D n r DRLO DRHI : Z)
            (s8 s9 s10 s11 : word).
  Hypothesis KH : KHIGH <= lo.
  Hypothesis LOc : lo <= SPc - 80.
  Hypothesis SPR : 0 <= SPc < 2^47.
  Hypothesis Hn : 1 <= n < 2^31.
  Hypothesis HD : AddrAU.img_hi <= D.
  Hypothesis HDhi : D + n <= 2^47.
  Hypothesis RD : DRLO <= D /\ D + n <= DRHI /\ DRLO mod 64 = 0 /\ DRHI mod 64 = 0 /\ 0 <= DRLO /\ DRHI <= KEND.
  Hypothesis ABD : app_blk D (D + n).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (SPc - lo).
  Hypothesis RSH : rng RNG (shad DRLO) (shad DRHI - shad DRLO).

  Definition WK (Q : machine_state -> Prop) (mc : mem) (x8 x20 x23 : word) : Prop :=
    forall (mc' : mem) (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y21 y22 y28 y29 y30 y31 : word),
      munch [(SPc - 80, SPc)] mc mc' -> wmono asegs mc mc' -> mem_inv asegs mc' -> stk asegs mc' lo SPc ->
      evtF asegs RNG Q (MS (mkR y1 (Z_to_bv 64 SPc) gp tp y5 y6 y7 x8 y9 (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17
                                y18 (Z_to_bv 64 n) x20 y21 y22 x23 s8 s9 s10 s11 y28 y29 y30 y31)
                             F (Z_to_bv 64 (AddrAU.f____interceptor_vsnprintf + 0xfc)) fc None mc' (seg_rom asegs)).

  Lemma wchk : forall Q (mc : mem) (L : Z) (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x28 x29 x30 x31 : word),
    1 <= L <= n ->
    mem_inv asegs mc -> stk asegs mc lo SPc -> unpoisoned mc D (D + n) -> wr_at asegs mc (shad DRLO) (shad DRHI - shad DRLO) ->
    rt_got mc -> rt_shbase mc -> rt_layout mc ->
    WK Q mc x8 x20 x23 ->
    evtF asegs RNG Q (MS (mkR x1 (Z_to_bv 64 SPc) gp tp x5 x6 x7 x8 (Z_to_bv 64 L) (Z_to_bv 64 r) x11 x12 x13 x14 x15 x16 x17
                              (Z_to_bv 64 D) (Z_to_bv 64 n) x20 x21 x22 x23 s8 s9 s10 s11 x28 x29 x30 x31)
                           F (Z_to_bv 64 (AddrAU.f____interceptor_vsnprintf + 0xb4)) fc None mc (seg_rom asegs)).
  Proof.
    intros Q mc L x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x28 x29 x30 x31 HL MI ST UD WRD GOT SHB LAY K.
    destruct RD as (R1 & R2 & R3 & R4 & R5 & R6). unfold WK in K.
    pose proof (unpoisoned_sub _ _ _ D (D + L) UD ltac:(lia) ltac:(lia)) as UL.
    pose proof (app_blk_sub _ _ D (D + L) ABD ltac:(lia) ltac:(lia) ltac:(lia)) as AL.
    unfold KHIGH in KH.
    pose proof (munch_refl [(SPc - 80, SPc)] mc) as MU0. pose proof (wmono_refl asegs mc) as WM0.
    assert (SHB8 : 2147450880 <= shad DRLO) by (unfold shad, ASHOFF; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    zs. zs. zs.
    if_cases K2; zify_cond K2; change 18446744073709551615%Z with (Z.ones 64) in K2; rewrite Z.land_ones in K2 by lia.
    - (* L > 64: __asan_region_is_poisoned *)
      assert (L65 : 65 <= L) by (clear - K2 HL; Z.div_mod_to_equations; lia).
      zs. if_cases K3; zify_cond K3; try (exfalso; clear - K3 Hn; lia).
      zs. zs. zs. zs.
      remember (Z_to_bv 64 SPc) as spw eqn:Espw.
      assert (Hspw : bv_unsigned spw = SPc) by (subst spw; apply unsigned_lit; lia).
      call rip_spec.
      all: rewrite ?Hspw, ?unsigned_lit by lia.
      all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact RI
                 | (eapply rng_sub'; [exact RSTK | lia])
                 | (eapply rng_sub'; [exact RSH | rewrite !shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia])
                 | (unfold KHIGH; lia) | lia
                 | match goal with |- ?g => idtac "RIP-OPEN:" g; fail 1 end ].
      zs. zs. zs. if_lit.
      rewrite ?Hspw in *. subst spw. eapply K; eassumption.
    - (* L <= 64: the two shadow words *)
      assert (L64 : L <= 64) by (clear - K2 HL Hn; Z.div_mod_to_equations; lia).
      assert (SD1 : 0 <= Z.shiftr D 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SD2 : 0 <= Z.shiftr (D + L + -1) 3 < 2^44) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      do 11 zs.
      change 18446744073709551608%Z with (2^64 - 2^3). rewrite !land_align_down by lia. zsimp.
      destruct (shadow_probe8 asegs mc DRLO DRHI D WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w1 P1].
      destruct (shadow_probe8 asegs mc DRLO DRHI (D + L + -1) WRD ltac:(apply no_image_asan; lia) R3 R4 R5 ltac:(lia) ltac:(unfold KEND in R6; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      assert (AC1 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr D 3 - (2147450880 + Z.shiftr D 3) mod 8), 8%nat)) by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RSH eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 HL Hn HD; Z.div_mod_to_equations; lia).
      assert (AC2 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (D + L + -1) 3 - (2147450880 + Z.shiftr (D + L + -1) 3) mod 8), 8%nat)) by (apply (rng_acc_litZ' RNG _ _ _ 8 8 RSH eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 HL Hn HD; Z.div_mod_to_equations; lia).
      do 4 zs.
      if_cases K5; zify_cond K5.
      + (* the bytes *)
        destruct (unpoisoned_check_rd asegs mc D (D + L) (D + L + -1) 1 UL ltac:(lia) ltac:(lia) ltac:(lia) ltac:(clear - HD; Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
        unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
        assert (AC3 : acc_in RNG (Z_to_bv 64 (2147450880 + Z.shiftr (D + L + -1) 3), 1%nat)) by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RSH eq_refl eq_refl); unfold shad, ASHOFF; rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - R1 R2 R3 R4 R5 R6 HL Hn HD; Z.div_mod_to_equations; lia).
        zs. rewrite ?sxb_sval. do 5 zs.
        rewrite land7_mod. rewrite (aip_zero ((D + L + -1) mod 8) (sval b2)) by (clear - CK2 SR2 HD; Z.div_mod_to_equations; lia).
        zs. if_cases K6; zify_cond K6.
        * (* one granule: no bytes before the last one *)
          zs. zs. if_lit. eapply K; eassumption.
        * (* the bytes before the last granule, all zero *)
          assert (SL : 0 <= Z.shiftr D 3 /\ Z.shiftr D 3 * 8 <= D /\ Z.shiftr (D + L + -1) 3 * 8 <= D + L + -1)
            by (rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; clear - HD HL Hn; Z.div_mod_to_equations; lia).
          clear P1 P2 AC1 AC2.
          remember (2147450880 + Z.shiftr D 3) as c0 eqn:Ec0.
          assert (HC0 : 2147450880 + Z.shiftr D 3 <= c0 < 2147450880 + Z.shiftr (D + L + -1) 3) by (subst c0; lia).
          clear Ec0 K6.
          generalize (Z_to_bv 64 (sval b2)) as y14.
          remember (Z.to_nat (2147450880 + Z.shiftr (D + L + -1) 3 - c0)) as k eqn:Hk.
          revert c0 Hk HC0. induction k as [|k IH]; intros c0 Hk HC0 y14; [exfalso; lia|].
          pose proof (unpoisoned_full_rd asegs mc D (D + L) c0 UL ltac:(unfold shad, ASHOFF; lia)
                        ltac:(unfold ASHOFF; clear - HC0 SL; lia)) as RDc.
          assert (ACc : acc_in RNG (Z_to_bv 64 c0, 1%nat))
            by (apply (rng_acc_litZ' RNG _ _ _ 1 1 RSH eq_refl eq_refl); unfold shad, ASHOFF;
                clear - HC0 R1 R2 R3 R4 R5 R6 HL Hn HD; rewrite !Z.shiftr_div_pow2 in * by lia; change (2^3) with 8 in *;
                Z.div_mod_to_equations; lia).
          zs. zs. zs. zs.
          if_cases K7; zify_cond K7.
          -- apply IH; lia.
          -- zs. zs. if_lit. eapply K; eassumption.
      + (* both words zero *) eapply K; eassumption.
  Qed.
End WCHK.

Definition ICVSN_FRAME : Z := 2160.
(** the interceptor's frame and musl vsnprintf's depth (VSN_DEPTH) *)
Definition ICVSN_DEPTH : Z := 8064.

(** POST (as vsnprintf's): a0 = r, s0 .. s7 and ra restored, the destination holds the first min(r, n - 1) bytes and
    the NUL, memory changed only in the stack window and the destination *)
Definition icvsn_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (D n : Z) (r : Z) (o : list Z) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
  vsnA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r o lo canary m.

Definition icvsn_stmt : Prop :=
  forall RNG (rstk rpfx RDst : region)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (D n A VA : Z) (junk : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
         (lo : Z) (canary : word),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
    rw_cells asegs m D [CB (Z.to_nat n) junk] -> 1 <= n < 2^31 ->
    pc_str RNG m A fmt -> (A + zlength fmt + 1 <= STATIC_SPLIT) ->
    pass1_ok (fmt ++ [0]) = true -> printf_pieces (fmt ++ [0]) args = Some (ps, r) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [] ->
    va_area m VA slots -> pc_args RNG m slots args -> args_ok3 0 0 0 D n RNG m lo (bv_unsigned sp) 0 slots args ->
    stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - ICVSN_DEPTH) -> (KHIGH <= lo) -> bv_unsigned sp < 2^47 ->
    ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    (GLOBALS_TOP <= D) -> (D + n <= 2^47) -> (D + n <= lo \/ bv_unsigned sp <= D) ->
    (bv_unsigned sp <= VA) -> (VA + 8 * zlength slots <= 2^47) -> (D + n <= VA \/ VA + 8 * zlength slots <= D) ->
    ashenv m ->
    rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk ->
    rclean m rpfx -> inreg rpfx AddrAU.a_printf_core_3 9 -> rclean m RDst -> inreg RDst D n ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG VA (8 * zlength slots) -> rng RNG D n ->
    rrng RNG rstk -> rrng RNG rpfx -> rrng RNG RDst ->
    evtF asegs RNG (icvsn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAU.f____interceptor_vsnprintf) fc None m (seg_rom asegs)).

Section ICVSN.
  Hypothesis PCG : pcg_stmt.

  Lemma icvsn_epi : forall (RNG : footprint)
      (rstk rpfx : region)
      (DLO DHI DRLO DRHI : Z)
      (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (D n A VA : Z)
      (junk : list byte)
      (fmt : list Z)
      (slots : list word)
      (args : list parg)
      (ps : list (list Z))
      (r lo : Z)
      (canary : word)
      (m0 x28 : mem)
      (Hn : 1 <= n < 2 ^ 31)
      (PSTR : pc_str RNG m A fmt)
      (HSS : A + zlength fmt + 1 <= AddrAU.d__ZTVN11__sanitizer17SymbolizerProcessE + 48)
      (P1 : pass1_ok (fmt ++ [0]) = true)
      (PP : printf_pieces (fmt ++ [0]) args = Some (ps, r))
      (FPC : fp_calls (length (fmt ++ [0])) (fmt ++ [0]) args = [])
      (PCA : pc_args RNG m slots args)
      (AOK : args_ok3 0 0 0 D n RNG m lo (bv_unsigned sp) 0 slots args)
      (LO : lo <= bv_unsigned sp - 8064)
      (KH : KHIGH <= lo)
      (SPHI : bv_unsigned sp < 2 ^ 47)
      (m3 : mem)
      (SSP1 : rw_cells asegs m3 (addr! got_ssp) [C8 (Z_to_bv 64 AddrAU.d___stack_chk_guard)])
      (SSP2 : rw_cells asegs m3 AddrAU.d___stack_chk_guard [C8 canary])
      (FRM : frm0 fc)
      (HD : AddrAU.img_hi <= D)
      (HDhi : D + n <= 2 ^ 47)
      (SEPD0 : D + n <= lo \/ bv_unsigned sp <= D)
      (HVA : bv_unsigned sp <= VA)
      (VAHI : VA + 8 * zlength slots <= 2 ^ 47)
      (SEPDV : hideA (D + n <= VA \/ VA + 8 * zlength slots <= D))
      (ENV : ashenv m)
      (RCS : rclean m rstk)
      (RSlo : r_lo rstk <= lo)
      (RShi : bv_unsigned sp <= r_hi rstk)
      (RCP : rclean m rpfx)
      (RPF : inreg rpfx AddrAU.a_printf_core_3 9)
      (RCD : rclean m {| r_lo := DLO; r_hi := DHI; r_rlo := DRLO; r_rhi := DRHI |})
      (RDI : DLO <= D /\ D + n <= DHI)
      (RGstk : rng RNG lo (bv_unsigned sp - lo))
      (RGimg : rng_aimg RNG)
      (RGva : rng RNG VA (8 * zlength slots))
      (RGD : rng RNG D n)
      (RRS : rrng RNG rstk)
      (RRP : rrng RNG rpfx)
      (RRD : rng RNG (shad DRLO) (shad DRHI - shad DRLO))
      (GLO : AddrAU.img_hi <= lo)
      (Rq : 0 <= bv_unsigned sp < 2 ^ 64)
      (DB : 0 <= D /\ D + Z.of_nat (Z.to_nat n + 0) <= 2 ^ 64)
      (SHD : shclean m DLO DHI DRLO DRHI)
      (LTD : DLO < DHI)
      (UD : unpoisoned m DLO DHI)
      (HU1 : DRLO <= DLO)
      (HU2 : DHI <= DRHI)
      (HU3 : DRLO mod 64 = 0)
      (HU4 : DRHI mod 64 = 0)
      (HU5 : 0 <= DRLO)
      (HU6 : DRHI <= KEND)
      (WRD : wr_at asegs m3 (shad DRLO) (shad DRHI - shad DRLO))
      (ABD : app_blk DLO DHI)
      (UD1 : unpoisoned m D (D + n))
      (ABD1 : app_blk D (D + n))
      (DAPP : D + n + 8 <= KLOW \/ KHIGH <= D)
      (AW : appW [(lo, bv_unsigned sp); (D, D + n)])
      (AS : ashsafe [(lo, bv_unsigned sp); (D, D + n)])
      (HW : Forall (fun iv : Z * Z => GLOBALS_TOP <= iv.1) [(lo, bv_unsigned sp); (D, D + n)])
      (GOT : rt_got m3)
      (SHB : rw_cells asegs m3 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)])
      (INI : rt_inited m3)
      (LAY : rw_cells asegs m3 AddrAU.d__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 140737488355327); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)])
      (RPV : rt_real_printf m3)
      (CKP : rw_cells asegs m3 (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)])
      (MU : munch [(lo, bv_unsigned sp); (D, D + n)] m m3)
      (WM : wmono asegs m m3)
      (junk0 jlo jhi : list byte)
      (x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : word)
      (POST : rt_inited m3)
      (x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (MI : mem_inv asegs x28)
      (y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 : word)
      (Ft : bvmap 5 word)
      (fc' : bv 32)
      (junk' : list byte)
      (MI3 : mem_inv asegs m3)
      (FRM' : frm0 fc')
      (FOK : forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      (ST3 : stk asegs m3 lo (bv_unsigned sp + -2160))
      (SSP3 : ssp_cells m3 canary)
      (DST3 : rw_cells asegs m3 D [CB (Z.to_nat (zlength (concat ps) `min` (n - 1))) (zb (firstn (Z.to_nat (zlength (concat ps) `min` (n - 1))) (concat ps))); CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - zlength (concat ps) `min` (n - 1))) junk'])
      (LR : r = zlength (concat ps))
      (LR0 : 0 <= r)
      (RMAX : r <= INT_MAX)
      (UD3 : unpoisoned m3 D (D + n))
      (WRD3 : wr_at asegs m3 (shad DRLO) (shad DRHI - shad DRLO))
      (FR : rw_cells asegs m3 (bv_unsigned sp + -2160) [CB 2064 jlo; C8 (Z_to_bv 64 VA); C8 (Z_to_bv 64 VA); CB 8 (skipn 16 (firstn 24 (firstn 32 (firstn 40 (firstn 48 (firstn 56 (firstn 64 (firstn 72 (firstn 80 (firstn 88 jhi)))))))))); C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (mc' : mem) (y1 y0 y2 y3 y9 y11 y12 y13 y14 y15 y16 y17 y18 y21 y22 y4 y8 y10 y19 : word), munch [(bv_unsigned sp + -2160 - 80, bv_unsigned sp + -2160)] m3 mc' -> wmono asegs m3 mc' -> mem_inv asegs mc' -> stk asegs mc' lo (bv_unsigned sp + -2160) -> evtF asegs RNG (icvsn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m) (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp y0 y2 y3 sp y9 (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17 y18 (Z_to_bv 64 n) (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) y21 y22 s7 s8 s9 s10 s11 y4 y8 y10 y19) Ft (Z_to_bv 64 (AddrAU.f____interceptor_vsnprintf + 252)) fc' None mc' (seg_rom asegs)).
  Proof.
    intros RNG rstk rpfx DLO DHI DRLO DRHI ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D n A VA junk fmt slots args ps r lo canary m0 x28 Hn PSTR HSS P1 PP FPC PCA AOK LO KH SPHI m3 SSP1 SSP2 FRM HD HDhi SEPD0 HVA VAHI SEPDV ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD GLO Rq DB SHD LTD UD HU1 HU2 HU3 HU4 HU5 HU6 WRD ABD UD1 ABD1 DAPP AW AS HW GOT SHB INI LAY RPV CKP MU WM junk0 jlo jhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 POST x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 MI y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 Ft fc' junk' MI3 FRM' FOK ST3 SSP3 DST3 LR LR0 RMAX UD3 WRD3 FR.
      intros mc' q1 q5 q6 q7 q9 q11 q12 q13 q14 q15 q16 q17 q18 q21 q22 q28 q29 q30 q31 MUw WMw MIw STw.
      lazymatch type of FR with rw_cells _ _ _ ?cs =>
        assert (FRw : rw_cells asegs mc' (bv_unsigned sp + -2160) cs)
          by (eapply rw_cells_transport; [exact FR | exact MUw | exact WMw | cbn [disjoint_from]; lia]) end.
      assert (DSTw : rw_cells asegs mc' D [CB (Z.to_nat (Z.min (zlength (concat ps)) (n - 1))) (zb (firstn (Z.to_nat (Z.min (zlength (concat ps)) (n - 1))) (concat ps)));
                                         CB 1 [Z_to_bv 8 0]; CB (Z.to_nat (n - 1 - Z.min (zlength (concat ps)) (n - 1))) junk'])
        by (eapply rw_cells_transport; [exact DST3 | exact MUw | exact WMw | cbn [disjoint_from cells_size csize Nat.add]; lia]).
      assert (SSP1w : rw_cells asegs mc' (addr! got_ssp) [C8 (Z_to_bv 64 AddrAU.d___stack_chk_guard)])
        by (eapply rw_cells_transport; [exact SSP1 | exact MUw | exact WMw | cbn [disjoint_from cells_size csize Nat.add]; lia]).
      assert (SSP2w : rw_cells asegs mc' AddrAU.d___stack_chk_guard [C8 canary])
        by (eapply rw_cells_transport; [exact SSP2 | exact MUw | exact WMw | cbn [disjoint_from cells_size csize Nat.add]; lia]).
      do 12 zs.
      (*                (speed): release_frame's cbn sizes the 2160-byte list in unary nat (17 s); the size by vm_compute *)
      lazymatch type of FRw with rw_cells _ _ _ ?cs =>
        assert (CSZ : Z.of_nat (cells_size cs) = 2160) by (vm_compute; reflexivity) end.
      eapply stk_release in FRw; [ | exact STw | lia ]. clear STw. rename FRw into STw.
      rewrite CSZ in STw. clear CSZ.
      replace (bv_unsigned sp + -2160 + 2160)%Z with (bv_unsigned sp) in STw by ring.
      try replace (bv_unsigned sp + -2160 + 128 + 2032)%Z with (bv_unsigned sp) by lia. rewrite ?(Z_to_bv_bv_unsigned sp).
      apply evtF_done. unfold icvsn_post, vsnA_post. cbv zeta. repeat (lazymatch goal with |- ex _ => eexists end).
      split; [cbv delta [mkR]; reflexivity|].
      split. { eapply munch_trans; [exact MU | eapply munch_weaken; [|exact MUw]]. unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia. }
      split; [eapply wmono_trans; [exact WM | exact WMw]|]. split; [eassumption|]. split; [exact FRM'|]. split; [exact FOK|].
      split; [eassumption|]. split; [split; [exact SSP1w | exact SSP2w]|]. exact DSTw.
  Qed.

  Theorem icvsn_proof : icvsn_stmt.
  Proof.
    unfold icvsn_stmt. intros until canary.
    intros -> -> -> -> DST Hn PSTR HSS P1 PP FPC VAA PCA AOK ST LO KH SPHI SSP MI FRM HD HDhi SEPD0 HVA VAHI SEPDV
      ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD.
    unfold ICVSN_DEPTH, GLOBALS_TOP, STATIC_SPLIT in *.
    assert (GLO : AddrAU.img_hi <= lo) by (unfold KHIGH in KH; lia).
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (rw_cells_bound _ _ _ _ DST) as DB. cbn [cells_size csize Nat.add] in DB.
    unfold va_area in VAA. destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    (* the destination's shadow facts, for the write check *)
    pose proof (rclean_shclean _ _ RCD) as SHD. pose proof (rclean_lt _ _ RCD) as LTD.
    destruct RDst as [DLO DHI DRLO DRHI]. unfold inreg, rrng in RDI, RRD. cbn [r_lo r_hi r_rlo r_rhi] in *.
    pose proof SHD as SHD0. destruct SHD0 as (UD & HUD & WRD & ABD).
    pose proof (unpoisoned_sub _ _ _ D (D + n) UD ltac:(lia) ltac:(lia)) as UD1.
    pose proof (app_blk_sub _ _ D (D + n) ABD ltac:(lia) ltac:(lia) ltac:(lia)) as ABD1.
    assert (DAPP : D + n + 8 <= KLOW \/ KHIGH <= D) by (clear - ABD RDI; unfold app_blk in *; lia).
    assert (AW : appW [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply appW_cons; [right; exact KH|]. apply appW_cons; [|apply appW_nil]. cbn [fst snd]. lia. }
    assert (AS : ashsafe [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { apply ashsafe_cons_high; [lia|]. apply ashsafe_cons_high; [lia|]. apply ashsafe_nil. }
    assert (HW : Forall (fun iv => GLOBALS_TOP <= fst iv) [(lo, bv_unsigned sp); (D, D + n)]%Z).
    { unfold GLOBALS_TOP. repeat constructor; cbn [fst]; lia. }
    (* the runtime cells this code reads *)
    pose proof ENV as ENVc. destruct ENVc as (GOT & RIC & SHB & INI & LAY & RMEM & RPV & WCS & RRDc & C1 & C2 & C3 & CKP & C5).
    clear RIC RMEM WCS RRDc C1 C2 C3 C5.
    (*                (r2 port fix): the flag cell's base in addr! form (a numeral; same value), as in I_vfprintf_snA *)
    change (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)
      with (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x50)) in CKP.
    recell CKP 0%nat 1%nat [C4 (Z_to_bv 64 0); C1 (Z_to_bv 8 1); CB 3 (repeat (Z_to_bv 8 0) 3)].
    pose proof (munch_refl [(lo, bv_unsigned sp); (D, D + n)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    (* the frame *)
    carve_frame 2160%nat ST.
    (*                (speed): the frame's 2160-byte block split [2064 | 96] before the walk. Only the top 96 bytes are
       written here (register saves, the va_list words); stores into one CB 2160 cell sized it in unary nat (3.0 s of the
       Qed). The low 2064 bytes are hidden and carried ONCE to the epilogue by MUf, a munch over everything the walk and its
       callees write (the stack below the frame, the frame's top 96 bytes, the destination) *)
    apply (rw_cells_split_CB asegs _ _ [] 2160%nat _ [] [2064; 96]%nat) in FR; [|reflexivity]. cbn [app mk_CB_cells] in FR.
    apply (proj1 (rw_cells_app asegs _ _ [_] _)) in FR. destruct FR as [FRlo FR].
    match type of FRlo with rw_cells _ _ _ [CB _ ?j] => set (jlo := j) in * end. clearbody jlo.
    match type of FR with rw_cells _ _ _ [CB _ ?j] => set (jhi := j) in FR end. clearbody jhi.
    assert (CSlo : Z.of_nat (cells_size [CB 2064 jlo]) = 2064) by (vm_compute; reflexivity).
    rewrite CSlo in FR. replace (bv_unsigned sp + -2160 + 2064)%Z with (bv_unsigned sp + -96)%Z in FR by lia.
    pose proof (munch_refl [(lo, bv_unsigned sp + -2160); (bv_unsigned sp + -96, bv_unsigned sp); (D, D + n)]%Z m) as MUf.
    pose proof (wmono_refl asegs m) as WMf.
    match type of FRlo with ?T => change T with (hideA T) in FRlo end.
    (*                (speed): the two separations no walk step below needs, hidden until their use (lia splits on them) *)
    match type of SEPDV with ?T => change T with (hideA T) in SEPDV end.
    match type of DAPP with ?T => change T with (hideA T) in DAPP end.
    zs. zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs. zs.
    zs. zs. zs. zs. zs. zs.
    call_sp tryinit_spec.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | eassumption | exact KH | exact RGimg | (eapply rng_sub'; [exact RGstk | lia]) | lia
               | match goal with |- ?g => idtac "TRY-OPEN:" g; fail 1 end ].
    zs. if_lit.
    zs. zs. zs. zs. cbv beta. rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.I_printf_lib.unsigned_lit8 by lia. zs. zs. if_lit.
    zs. zs. zs. zs. zs.
    (* printf_common *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV1;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR1;
      pose proof (pc_args_munch _ _ _ _ _ _ PCA MU WM AW HW) as PCA1
    end.
    call_sp PCG.
    all: first [ (lazymatch goal with |- evtF _ _ _ _ => idtac end) | reflexivity | exact PSTR1 | exact PCA1 | exact P1 | exact PP | exact FPC
               | exact ENV1 | exact KH | exact RGimg | exact RGva
               | eassumption | (right; lia) | (eapply rng_sub'; [exact RGstk | lia]) | (unfold PCG_STK; lia) | lia
               | match goal with |- ?g => idtac "PCG-OPEN:" g; fail 1 end ].
    clear ENV1 PSTR1 PCA1.
    (* REAL(vsnprintf) *)
    do 7 zs.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (ashenv_transport _ _ _ ENV MU WM AS) as ENV2;
      pose proof (pc_str_munch _ _ _ _ _ _ PSTR MU WM AW HW) as PSTR2;
      pose proof (pc_args_munch _ _ _ _ _ _ PCA MU WM AW HW) as PCA2;
      pose proof (rclean_transport _ _ _ _ RCS MU WM AW) as RCS2;
      pose proof (rclean_transport _ _ _ _ RCP MU WM AW) as RCP2;
      pose proof (rclean_transport _ _ _ _ RCD MU WM AW) as RCD2;
      pose proof (args_ok3_frameA _ _ _ _ _ _ _ _ _ AOK MU WM AW) as AOK2
    end.
    unfold hideA in SEPDV, DAPP.
    pose proof (vsnA_proof PCG) as VSN. unfold vsnA_stmt in VSN.
    eapply evtF_cut.
    { eapply (VSN RNG rstk rpfx (mkRegion DLO DHI DRLO DRHI)) with (D := D) (n := n) (A := A) (VA := VA) (junk := junk) (fmt := fmt)
          (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo) (canary := canary).
      all: unfold VSN_DEPTH, STATIC_SPLIT, GLOBALS_TOP, inreg, rrng in *; cbn [r_lo r_hi r_rlo r_rhi]; rewrite ?unsigned_lit by lia.
      all: first [ reflexivity | (rewrite ?Z_to_bv_bv_unsigned; reflexivity) | (unfold ssp_cells; split; eassumption)
                 | exact PSTR2 | exact PCA2 | exact P1 | exact PP | exact FPC | exact ENV2 | exact RCS2 | exact RCP2 | exact RCD2
                 | exact RPF | exact KH | exact RGimg | exact RGva | exact RGD | exact RRS | exact RRP | exact RRD
                 | (eapply args_ok3_spw; [exact AOK2 | lia])
                 | (eapply rng_sub'; [exact RGstk | lia])
                 | eassumption | lia
                 | match goal with |- ?g => idtac "VSN-OPEN:" g; fail 1 end ]. }
    clear VSN ENV2 PSTR2 PCA2 RCS2 RCP2 RCD2 AOK2.
    cbv beta. intros ms' P. unfold vsnA_post in P. cbv zeta in P. rewrite ?unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y28 & y29 & y30 & y31 & Ft & fc' & junk' & m3 & -> &
                   MUc & WMc & MI3 & FRM' & FOK & ST3 & SSP3 & DST3).
    (*                (speed): VAA and DST are dropped by the transport (vsnprintf wrote them); clear them before it, and
       hide the two separations it does not need *)
    clear VAA DST.
    match type of SEPDV with ?T => change T with (hideA T) in SEPDV end.
    match type of DAPP with ?T => change T with (hideA T) in DAPP end.
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call asegs mm m3 MUc WMc; clear MUc WMc end.
    unfold hideA in DAPP.
    fix_ret.
    pose proof (printf_pieces_length _ _ _ _ PP) as LR. pose proof (zlength_nonneg (concat ps)) as LR0. rewrite <- LR in LR0.
    assert (RMAX : r <= 2147483647).
    { pose proof (printf_pieces_le _ _ _ _ PP) as RL. unfold INT_MAX in RL. exact RL. }
    (* the facts the write check reads, at m3 *)
    pose proof (unpoisoned_munch _ _ _ _ _ UD1 MU ltac:(cbn [disjoint_from]; rewrite !shad_div; unfold ASHOFF; clear - DAPP HD HDhi KH LO GLO Rq; unfold KLOW, KHIGH in *; Z.div_mod_to_equations; lia)) as UD3.
    pose proof WRD as WRD3.
    destruct HUD as (HU1 & HU2 & HU3 & HU4 & HU5 & HU6).
    (*                (speed): the frame's low 2064 bytes carried to m3 by MUf, and the frame joined back into one list *)
    unfold hideA in FRlo.
    eapply rw_cells_transport in FRlo; [ | exact MUf | exact WMf | rewrite CSlo; cbn [disjoint_from]; lia ].
    clear MUf WMf.
    lazymatch type of FR with rw_cells _ ?mm _ ?cs =>
      assert (FRj : rw_cells asegs mm (bv_unsigned sp + -2160) ([CB 2064 jlo] ++ cs))
        by (apply (proj2 (rw_cells_app asegs _ _ _ _)); split; [exact FRlo | rewrite CSlo;
            replace (bv_unsigned sp + -2160 + 2064)%Z with (bv_unsigned sp + -96)%Z by lia; exact FR]) end.
    clear FR FRlo CSlo. rename FRj into FR. cbn [app] in FR.
    (* the epilogue, after the write check *)
    assert (EPI : forall (mc' : mem) (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y21 y22 y28 y29 y30 y31 : word),
      munch [(bv_unsigned sp + -2160 - 80, bv_unsigned sp + -2160)] m3 mc' -> wmono asegs m3 mc' -> mem_inv asegs mc' ->
      stk asegs mc' lo (bv_unsigned sp + -2160) ->
      evtF asegs RNG (icvsn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F D n r (concat ps) lo canary m)
        (MS (mkR y1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp y5 y6 y7 sp y9 (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17
                 y18 (Z_to_bv 64 n) (Z_to_bv 64 AddrAU.d__ZN11__sanitizer21common_flags_dont_useE) y21 y22 s7 s8 s9 s10 s11 y28 y29 y30 y31)
            Ft (Z_to_bv 64 (AddrAU.f____interceptor_vsnprintf + 0xfc)) fc' None mc' (seg_rom asegs))).
    {
      exact (icvsn_epi RNG rstk rpfx DLO DHI DRLO DRHI ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D n A VA junk fmt slots args ps r lo canary m0 x28 Hn PSTR HSS P1 PP FPC PCA AOK LO KH SPHI m3 SSP1 SSP2 FRM HD HDhi SEPD0 HVA VAHI SEPDV ENV RCS RSlo RShi RCP RPF RCD RDI RGstk RGimg RGva RGD RRS RRP RRD GLO Rq DB SHD LTD UD HU1 HU2 HU3 HU4 HU5 HU6 WRD ABD UD1 ABD1 DAPP AW AS HW GOT SHB INI LAY RPV CKP MU WM junk0 jlo jhi x x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 POST x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 MI y5 y6 y7 d1 d2 d3 d4 d5 d6 d7 y28 y29 y30 y31 Ft fc' junk' MI3 FRM' FOK ST3 SSP3 DST3 LR LR0 RMAX UD3 WRD3 FR). }
    (* the write check's facts *)
    assert (RDb : DRLO <= D /\ D + n <= DRHI /\ DRLO mod 64 = 0 /\ DRHI mod 64 = 0 /\ 0 <= DRLO /\ DRHI <= KEND) by lia.
    (* the write check of [D, D + min(n, r + 1)) *)
    zs. if_cases K0; zify_cond K0. { exfalso. rewrite ?signed_lit_small64 in K0 by lia. lia. }
    zs. zs. zs.
    destruct (Z.lt_ge_cases (r + 1) 2147483648) as [RS | RB].
    - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.SFW1_lemmas.swrap32_small (r + 1)) by lia.
      if_cases K1; zify_cond K1.
      + (* r + 1 <= n: L = r + 1 *)
        zs. zs. zs. zs. zs. if_cases K1b; zify_cond K1b; [ | exfalso; rewrite ?zb_lxor_ones in K1b by lia; lia ].
        eapply (wchk RNG gp tp Ft fc' lo (bv_unsigned sp + -2160) D n r DRLO DRHI s8 s9 s10 s11).
        all: first [ exact EPI | exact KH | exact UD3 | exact WRD3 | exact ABD1 | exact RGimg | exact RRD | exact RDb
                   | eassumption | (eapply rng_sub'; [exact RGstk | lia]) | lia
                   | match goal with |- ?g => idtac "W1-OPEN:" g; fail 1 end ].
      + (* n < r + 1: L = n *)
        zs. zs. zs. zs. if_cases K1b; zify_cond K1b; [ exfalso; rewrite ?zb_lxor_ones in K1b by lia; lia | ].
        eapply (wchk RNG gp tp Ft fc' lo (bv_unsigned sp + -2160) D n r DRLO DRHI s8 s9 s10 s11).
        all: first [ exact EPI | exact KH | exact UD3 | exact WRD3 | exact ABD1 | exact RGimg | exact RRD | exact RDb
                   | eassumption | (eapply rng_sub'; [exact RGstk | lia]) | lia
                   | match goal with |- ?g => idtac "W2-OPEN:" g; fail 1 end ].
    - (* r = INT_MAX: r + 1 wraps in addw; L = n *)
      assert (Er : r = 2147483647) by lia. clear LR LR0 RMAX RB. subst r.
      change (bv_swrap 32 (2147483647 + 1)) with (-2147483648).
      if_cases K1; zify_cond K1; [ exfalso; clear - K1 Hn; lia | ].
      zs. zs. zs. zs. if_cases K1b; zify_cond K1b; [ exfalso; rewrite ?zb_lxor_ones in K1b by lia; lia | ].
      eapply (wchk RNG gp tp Ft fc' lo (bv_unsigned sp + -2160) D n 2147483647 DRLO DRHI s8 s9 s10 s11).
      all: first [ exact EPI | exact KH | exact UD3 | exact WRD3 | exact ABD1 | exact RGimg | exact RRD | exact RDb
                 | eassumption | (eapply rng_sub'; [exact RGstk | lia]) | lia
                 | match goal with |- ?g => idtac "W3-OPEN:" g; fail 1 end ].
  Qed.
End ICVSN.

End CANSEC1.

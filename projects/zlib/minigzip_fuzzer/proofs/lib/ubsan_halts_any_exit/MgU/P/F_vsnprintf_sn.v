(* gzio c3: musl's vsnprintf (gzio 0x2d730) for n >= 1 (gzvprintf passes state->size): the 232-byte FILE in
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
(* reloc_lits: moved to the unpatched link (inv3) *)
   its frame, memset to zero, then write = sn_write, buf = its one-byte buf, lock = lbf = -1, cookie = {s, n-1}
   right after the FILE; *s = 0; vfprintf on that FILE (P/MgU.P.F_vfprintf_sn.v); the canary.  The destination ends
   as sn_write left it: k = min(n-1, |text|) bytes of the text, a NUL, the rest of the old bytes. *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import SFModel Arr SysStep Image FP ITree Nodes Decode Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Bytes PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memset.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_fwritex.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_pop_arg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Printf_mlib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_printf_core.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_towrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_vfprintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_snsink5.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_sn_flush.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_vfprintf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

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
Open Scope Z_scope.
Open Scope mspec_scope.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac lia ::= clear_big; lia3.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* sb zero, *c.s = 0: the stored byte, a literal, as a cell *)
Local Ltac cell_of_bytes bs ::=
  lazymatch bs with
  | le8 ?v => constr:(C8 v)
  | le4 ?v => constr:(C4 v)
  | le2 ?v => constr:(C2 v)
  | [?b] => constr:(C1 b)
  | le1 (zxb ?b) => constr:(C1 b)
  | le1 (Z_to_bv 64 0) => constr:(C1 (Z_to_bv 8 0))
  end.
Ltac zs := zstep; try (fix_litstore; mem_after_store_opt).
Ltac fix_ret := lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
  replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.

(* the FILE right after memset(&f, 0, 232), cut where vsnprintf's stores land *)
Definition file_zero_cells : list cell :=
  [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 0); CB 72 (repeat (Z_to_bv 8 0) 72)].

Lemma file_zero_of_memset : forall m A,
  rw_cells usegs m A [CB (Z.to_nat 232) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 232))] -> rw_cells usegs m A file_zero_cells.
Proof. intros m A H. eapply rw_cells_recast5; [exact H | cbn; repeat split; try exact I | reflexivity]. Qed.

(* sw -1 into the lock and lbf words: the same four bytes as the FILE's 0xffffffff *)
Lemma le4_m1 : le4 (Z_to_bv 64 (-1)) = le4 (Z_to_bv 64 4294967295).
Proof.
  unfold le4. rewrite !unsigned_lit_wrap.
  rewrite <- (Z_to_le_bytes_mod 4 ((-1) mod 2^64) 32) by lia.
  rewrite <- (Z_to_le_bytes_mod 4 (4294967295 mod 2^64) 32) by lia.
  reflexivity.
Qed.

(* c.n = n ? n-1 : 0 as compiled, for n >= 1 *)
Lemma cookie_n_sn : forall n, 1 <= n < 2^64 ->
  Z.land (Z.land (Z.b2z (n <? n + -1) + -1) 18446744073709551615) (n + -1) = n - 1.
Proof.
  intros n H. replace (n <? n + -1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
  change (Z.land (0 + -1) 18446744073709551615) with (Z.ones 64).
  rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
Qed.

(* the format's strings apart from *c.s = 0: each string, its NUL, and the bytes up to the next 8-aligned address
   (the part of arg_ok's slack the word-wise reads need) miss [Sd, Sd + 1) *)
Definition arg_off (Sd : Z) (w : word) (a : parg) : Prop :=
  match a with
  | PA_s s => bv_unsigned w + zlength s + 1 + (- (bv_unsigned w + zlength s + 1)) mod 8 <= Sd \/ Sd + 1 <= bv_unsigned w
  | _ => True
  end.
Fixpoint args_off (Sd : Z) (slots : list word) (args : list parg) : Prop :=
  match args with
  | [] => True
  | a :: args' => match slots with [] => True | w :: slots' => arg_off Sd w a /\ args_off Sd slots' args' end
  end.

Lemma arg_ok_vsn2 : forall Fp B BS m m' Sd lo sp sp' ap w a,
  arg_ok Fp B BS m lo sp ap w a -> arg_off Sd w a -> Sd + 1 <= lo -> lo <= sp' -> sp' <= sp ->
  munch [(lo, sp); (Sd, Sd + 1)] m m' -> arg_ok Fp B BS m' lo sp' ap w a.
Proof.
  intros until a. intros H HO HS Hl Hsp MU. destruct a as [s| |i|u|u|d]; cbn in H, HO |- *; try exact H.
  destruct H as (slack & BY & HF & PAD & NZ & D1 & D2 & D3 & D4).
  exists (firstn (Z.to_nat ((- (bv_unsigned w + zlength s + 1)) mod 8)) slack).
  assert (Lf : zlength (firstn (Z.to_nat ((- (bv_unsigned w + zlength s + 1)) mod 8)) slack)
               = (- (bv_unsigned w + zlength s + 1)) mod 8).
  { pose proof (Z.mod_pos_bound (- (bv_unsigned w + zlength s + 1)) 8 ltac:(lia)). unfold zlength in *.
    rewrite length_firstn. lia. }
  split.
  - eapply bytes_at_transport; [| exact MU |].
    + rewrite <- (firstn_skipn (Z.to_nat ((- (bv_unsigned w + zlength s + 1)) mod 8)) slack) in BY.
      rewrite app_comm_cons, app_assoc in BY. apply bytes_at_app in BY. exact (proj1 BY).
    + cbn [disjoint_from]. rewrite length_app, zb_length5. cbn [length]. unfold zlength in *. lia.
  - unfold zlength in *. repeat (split; [first [assumption | lia]|]). lia.
Qed.
Lemma args_ok_vsn2 : forall Fp B BS m m' Sd lo sp sp' ap ws args,
  args_ok Fp B BS m lo sp ap ws args -> args_off Sd ws args -> Sd + 1 <= lo -> lo <= sp' -> sp' <= sp ->
  munch [(lo, sp); (Sd, Sd + 1)] m m' -> args_ok Fp B BS m' lo sp' ap ws args.
Proof.
  intros Fp B BS m m' Sd lo sp sp' ap ws args. revert ws. induction args as [|a args IH]; intros ws H HO HS Hl Hsp MU;
    [destruct ws; exact I|].
  cbn [args_ok args_off] in H, HO |- *. destruct ws as [|w ws]; [exact H|]. destruct H as [H1 H2]. destruct HO as [O1 O2].
  split; [eapply arg_ok_vsn2; eassumption | apply IH; assumption].
Qed.

Section Vsn.
  Variable FPP : Z -> Z -> Z -> Z -> Z -> option (list Z * Z).

  Definition VSN_DEPTH : Z := VF_DEPTH + 304.

  (** after vsnprintf: the result [r] in a0; the destination's first k = min(n-1, |text|) bytes are the
      text's, then a NUL, then its old bytes. *)
  Definition vsnprintf_sn_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (out : list Z) (r Sd n : Z) (jd : list byte) (lo : Z) (canary : word) (m : mem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom usegs)
      /\ munch [(lo, bv_unsigned sp); (Sd, Sd + n)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
      /\ frm0 fc'
      /\ (forall k : reg, bv_unsigned k <> 10 -> reg_get Ft k = reg_get F k)
      /\ stk usegs m' lo (bv_unsigned sp)
      /\ rw_cells usegs m' Sd [CB (Z.to_nat (Z.min (n - 1) (zlength out))) (firstn (Z.to_nat (Z.min (n - 1) (zlength out))) (zb out));
                               C1 (Z_to_bv 8 0);
                               CB (Z.to_nat (n - 1 - Z.min (n - 1) (zlength out))) (skipn (S (Z.to_nat (Z.min (n - 1) (zlength out)))) jd)]
      /\ ssp_cells m' canary.

  Definition vsnprintf_sn_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem)
           (Sd n A VA : Z) (jd : list byte) (fmt : list Z) (slots : list word) (args : list parg) (ps : list (list Z)) (r : Z)
           (lo : Z) (canary : word),
      let q := bv_unsigned sp in
      let qv := q - 304 in
      a0 = Z_to_bv 64 Sd -> a1 = Z_to_bv 64 n -> a2 = Z_to_bv 64 A -> a3 = Z_to_bv 64 VA ->
      rw_cells usegs m Sd [CB (Z.to_nat n) jd] -> (1 <= n) -> (Sd + n <= 65536 \/ GLOBALS_TOP <= Sd) -> (Sd + n <= lo) ->
      bytes_at usegs m A (zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> pass1_ok fmt = true ->
      va_area m VA slots -> args_ok qv (qv - 352) 80 m lo q (qv - VF_FRAME) slots args -> args_off Sd slots args ->
      printf_pieces_f FPP fmt args = Some (ps, r) -> zlength (concat ps) <= SN_CAP ->
      Forall (fpcall_stmt qv (qv - 352) 80 (SINK_snf qv (qv - 352) (qv - 368) (le8 (Z_to_bv 64 (qv + 232)) ++ repeat (Z_to_bv 8 0) 72))
                (TOPOK_sn (qv - 368)) (OUTFP_snfp FPP))
             (fp_calls (length fmt) fmt args) ->
      stk usegs m lo q -> (lo <= q - VSN_DEPTH) -> (GLOBALS_TOP <= lo) -> (q < 2^63) ->
      ssp_cells m canary -> mem_inv usegs m -> frm0 fc ->
      (65536 <= A) -> fmt_ok A (zlength fmt) VA ->
      (q <= VA) -> (VA + 8 * zlength slots <= 2^64) ->
      evt usegs (vsnprintf_sn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (concat ps) r Sd n jd lo canary m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (symaddr Symbols.Ubsan.s_vsnprintf)) fc None m (seg_rom usegs)).

  Theorem vsnprintf_sn_proof : vsnprintf_sn_stmt.
  Proof.
    unfold vsnprintf_sn_stmt. intros until canary. cbv zeta.
    intros -> -> -> -> DST N1 SG SLO BY HF P1 VAA AOK AOFF PP CAP FPC ST LO GLO QHI SSP MI FRM HA0 HA QVA VAHI.
    (* the destination's address is a byte address (it may lie below the image, so SG does not give it) *)
    pose proof (bytes_at_bound _ _ _ _ (rw_cells_bytes_at' _ _ _ _ DST)) as DZ.
    unfold VSN_DEPTH, VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, fmt_ok in *.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    pose proof (bytes_at_bound _ _ _ _ BY) as AB. pose proof (zb_length5 fmt) as LZB. rewrite LZB in AB.
    pose proof (u64s_length slots) as LU. unfold va_area in VAA. unfold zlength in *.
    destruct SSP as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    assert (LJ : length jd = Z.to_nat n) by (destruct DST as [[[W _] _] _]; exact W).
    pose proof (munch_refl [(lo, bv_unsigned sp); (Sd, Sd + n)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
    (* a second footprint, for the arguments' transport *)
    pose proof (munch_refl [(lo, bv_unsigned sp); (Sd, Sd + 1)]%Z m) as MU1.
    (* the destination: its first byte (vsnprintf's NUL) and the rest, whose size stays a variable *)
    apply (rw_cells_split_CB usegs _ _ [] (Z.to_nat n) jd [] [1%nat; (Z.to_nat n - 1)%nat]) in DST; [| cbn; lia].
    cbn [mk_CB_cells app] in DST.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in DST. destruct DST as [DST0 DSTr].
    cbn [cells_size csize Nat.add] in DSTr. change (Z.of_nat 1) with 1 in DSTr.
    rewrite (firstn_all2 (n := (Z.to_nat n - 1)%nat)) in DSTr by (rewrite length_skipn; lia).
    remember (Z.to_nat n - 1)%nat as nr eqn:Enr in DSTr.
    assert (NR : Z.of_nat nr = n - 1) by (clear - Enr N1; lia).
    assert (SD0 : Sd + 1 <= bv_unsigned sp + -304) by lia.
    assert (SDr : Sd + 1 + Z.of_nat nr <= bv_unsigned sp + -304) by lia.
    carve_frame 304%nat ST.
    apply (rw_cells_split_CB usegs _ _ [] 304 _ [] [232; 8; 8; 6; 1; 1; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
    cbn [mk_CB_cells app] in FR.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FR. destruct FR as [FZ0 FR]. cbn [cells_size csize Nat.add app] in FR.
    replace (bv_unsigned sp + -304 + Z.of_nat 232)%Z with (bv_unsigned sp + -72)%Z in FR by lia.
    (* prologue, the canary, s3 = dummy *)
    do 14 zs.
    (* beqz a1: n >= 1 *)
    if_cases KN; zify_cond KN; [exfalso; rewrite ?unsigned_lit in KN by lia; lia|].
    (* s3 = s; n ? n-1 : 0; the cookie *)
    do 7 zs.
    (* memset(&f, 0, 232) *)
    do 4 zs.
    call memset_callZ.
    1:{ exact FZ0. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    match goal with H : rw_cells _ _ (bv_unsigned sp + -304) [CB _ _] |- _ => apply file_zero_of_memset in H; rename H into FZ end. unfold file_zero_cells in FZ.
    (* write, buf, lock, lbf, cookie *)
    do 10 zs.
    (* *c.s = 0 *)
    zs0.
    (* vfprintf(&f, fmt, ap) *)
    do 4 zs.
    (* its FILE, cookie and destination as vfprintf_sn takes them *)
    replace (bv_unsigned sp + -72) with (bv_unsigned sp + -304 + 232) in FZ by lia.
    assert (FC : rw_cells usegs ltac:(lazymatch type of FZ with rw_cells _ ?mm _ _ => exact mm end) (bv_unsigned sp + -304)
                   (file_cells_ck 0 0 (Z_to_bv 64 0) 0 0 0 SN_WRITE (bv_unsigned sp + -49) 0 0 (Z_to_bv 64 0) 0xffffffff
                      (bv_unsigned sp + -304 + 232) (repeat (Z_to_bv 8 0) 72))).
    { eapply rw_cells_recast5; [exact FZ | cbn; repeat split; try exact I |].
      unfold file_cells_ck. cbn [cells_bytes cbytes]. rewrite le4_m1. reflexivity. }
    clear FZ.
    apply (proj1 (rw_cells_app usegs _ _ [_; _] _)) in FR. destruct FR as [CKc FR]. cbn [cells_size csize Nat.add app] in FR.
    replace (bv_unsigned sp + -72 + Z.of_nat 16)%Z with (bv_unsigned sp + -56)%Z in FR by lia.
    rewrite (cookie_n_sn n) in CKc by lia.
    replace (bv_unsigned sp + -72) with (bv_unsigned sp + -304 + 232) in CKc by lia.
    lazymatch goal with D0 : rw_cells _ ?mm Sd [C1 ?b] |- _ =>
      assert (DSTc : rw_cells usegs mm Sd [CB (Z.to_nat (n - 1) + 1) (Z_to_bv 8 0 :: skipn 1 jd)]);
      [ eapply rw_cells_recast5; [exact (rw_cells_cons1 _ _ _ _ D0 DSTr) | | ];
        [ cbn [cells_wf cell_wf length]; rewrite ?length_skipn; repeat split; try exact I; lia
        | cbn [cells_bytes cbytes app]; rewrite ?app_nil_r; reflexivity ]
      | clear D0 DSTr ] end.
    pose proof (vfprintf_sn_proof FPP) as VF. unfold vfprintf_sn_stmt in VF. cbv zeta in VF.
    eapply evt_cut.
    { eapply VF with (A := A) (VA := VA) (fmt := fmt) (slots := slots) (args := args) (ps := ps) (r := r) (lo := lo)
                     (canary := canary) (Fp := bv_unsigned sp + -304) (flags := Z_to_bv 64 0) (mode := Z_to_bv 64 0)
                     (wend := 0) (e := 0) (sbuf := bv_unsigned sp + -49) (rest72 := repeat (Z_to_bv 8 0) 72)
                     (D := Sd) (N := n - 1) (junkd := Z_to_bv 8 0 :: skipn 1 jd);
        clear VF; rewrite ?unsigned_lit by lia; unfold VF_FRAME, VF_DEPTH, GLOBALS_TOP, STATIC_SPLIT, fmt_ok, zlength.
      all: try reflexivity. all: try lia.
      all: first [ exact FC | exact CKc | exact DSTc | exact BY | exact HF | exact P1 | exact VAA | exact PP | exact CAP
                 | exact FPC | exact ST | exact FRM | split; [exact SSP1 | exact SSP2]
                 | eapply args_ok_vsn2; [exact AOK | exact AOFF | lia | lia | lia | exact MU1]
                 | assumption ]. }
    cbv beta. intros ms' P. clear VF MU1.
    unfold vfprintf_sn_post in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y0 & y1 & y2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y3 & y4 & y5 & y6 & Ft & fc' & m3 & flags' & mode'
                   & -> & MUc & WMc & MI3 & FRM' & FOK & ST3 & FC3 & FL3 & CK3 & DST3 & SSP3).
    lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m3 MUc WMc; clear MUc WMc; try clear MI end.
    fix_ret.
    clear SSP1 SSP2. destruct SSP3 as [SSP1 SSP2]. unfold got_ssp, ssp_guard in SSP1, SSP2.
    (* the canary *)
    zs. zs. zs. if_cases Kc; zify_cond Kc. { exfalso. clear -Kc. apply Kc. reflexivity. }
    do 7 zs.
    (* release the frame: the FILE, the cookie, the rest *)
    unfold file_cells_ck in FC3.
    lazymatch goal with F1 : rw_cells _ ?mm (bv_unsigned sp + -304) ?fl, C2 : rw_cells _ ?mm (bv_unsigned sp + -304 + 232) ?ck,
                        R3 : rw_cells _ ?mm (bv_unsigned sp + -56) ?rest |- _ =>
      assert (FALL : rw_cells usegs mm (bv_unsigned sp + -304) (fl ++ ck ++ rest));
      [ apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [exact F1|];
        apply (proj2 (rw_cells_app usegs _ _ _ _)); split; [cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact C2 | lia] |];
        cbn [cells_size csize Nat.add app]; eapply rwc_eq; [exact R3 | lia]
      | clear F1 C2 R3 ] end.
    cbn [app] in FALL.
    release_frame FALL ST3 (bv_unsigned sp).
    (* the destination: sn_write's third piece, past vsnprintf's NUL, is the old bytes' *)
    assert (ESK : forall k, skipn (S k) (Z_to_bv 8 0 :: skipn 1 jd) = skipn (S k) jd)
      by (intros k; cbn [skipn]; rewrite skipn_skipn; f_equal; lia).
    rewrite ESK in DST3. unfold zlength in DST3.
    apply evt_done. unfold vsnprintf_sn_post. unfold zlength.
    do 17 eexists.
    split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRM'|]. split; [exact FOK|].
    split; [assumption|].
    split; [exact DST3|].
    split; [exact SSP1 | exact SSP2].
  Qed.
End Vsn.

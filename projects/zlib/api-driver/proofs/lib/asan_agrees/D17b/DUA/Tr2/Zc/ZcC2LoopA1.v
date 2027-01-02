(* reloc14 e9f18603a13d908fe2ea49f64f340309 *)
(* unit-d            (ZC on ASan, W1 block 3a): compress2's straight-line pieces after deflateInit_ (+0x1c4 ..), on the
   dsl ASan image; S = the stream (s8), FA = the frame (s1), s4 = sourceLen, s5 = left, s6 = dest then max. The loop's
   stream accesses are unchecked (the stream is the frame's own object); only *destLen's store at the exit is.
   - c2_fail: deflateInit_ failed (a0 <> 0): to the epilogue (+0x284);
   - c2_setup: deflateInit_ succeeded: next_in = source (frame 24), avail_in = 0, next_out = dest, avail_out = 0,
     s6 = max ([a1115]), then to the out-refill (+0x208).
   U's DU/Zc/ZcC2TopU / ZcC2LoopU pieces at the ASan offsets. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcC2EntA1 ZcC2EntA2 ZcC2EpiA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* zlib 1.4 (      ,           ): compress2_z after deflateInit_ (+0x1c0); the out-refill is at +0x204. c2_setup's
   two roles swapped against 1.3.1: s6 holds SOURCE (stored to next_in) and the frame word FA + 24 holds DEST (read and
   stored to next_out). The instruction count, the branches and the resulting cells are the 1.3.1 ones. *)
Definition pcz_c2di_r : Z := (addr! (AddrA.f_compress2_z + 0x1c0)).
Definition pcz_c2out : Z := (addr! (AddrA.f_compress2_z + 0x204)).
(** the cursors' maximum, uInt's (C2_MAX) *)
Definition C2MAXZ : Z := 4294967295.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition c2F_C : cfg := CFG [] [] [] [pcz_c2rel] [].
Definition c2S_C : cfg := CFG [] [] [] [pcz_c2out] [].

(** deflateInit_ failed: straight to the epilogue *)
Lemma c2_fail : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (rc : Z),
  getr R 10 = zw rc -> 0 <= rc < 2 ^ 64 -> rc <> 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_c2di_r) M s6a_rom) (mkst R' (zw pcz_c2rel) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R rc H10 Hrc Hnz.
  unfold pcz_c2di_r, pcz_c2rel. symex_pc_lit.
  symexF s6a_segs c2F_C 4%nat [true] (@nil (option expr))
    [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
    NoRegions [rc] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_compress2_z + 0x1c0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (rewrite bv_eqb_lit0_ne; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2FAIL" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** deflateInit_ succeeded: the cursors, then the out-refill *)
Lemma c2_setup : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S src dst : Z),
  getr R 10 = zw 0 -> getr R 9 = zw FA -> getr R 24 = zw S -> getr R 22 = zw src ->
  AddrA.img_hi <= FA -> FA + 32 <= 2 ^ 47 -> AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 ->
  0 <= src < 2 ^ 64 -> 0 <= dst < 2 ^ 64 ->
  (S + 40 <= FA + 24 \/ FA + 32 <= S) ->
  cell s6a_segs M (FA + 24) 8 dst ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) ->
  rng RNG (FA + 24) 8 -> rng RNG S 40 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2di_r) M s6a_rom) (mkst R' (zw pcz_c2out) M' s6a_rom)
    /\ getr R' 22 = zw C2MAXZ
    /\ (forall q, reg_in q [11; 22]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' S 8 src /\ cell s6a_segs M' (S + 8) 4 0 /\ cell s6a_segs M' (S + 24) 8 dst
    /\ cell s6a_segs M' (S + 32) 4 0
    /\ agree_out [(S, 12); (S + 24, 12)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA S src dst H10 H9 H24 H22 HFA HFA2 HS HS2 HS8 Hsrc Hdst DFS CS WS Rf Rs.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  unfold pcz_c2di_r, pcz_c2out. symex_pc_lit.
  symexF s6a_segs c2S_C 16%nat [false; true] [RVal (EVar 35%nat)]
    [(10, ELit 0); (9, EVar 32%nat); (24, EVar 33%nat); (22, EVar 34%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64)]
    NoRegions [FA; S; src; dst] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_compress2_z + 0x1c0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2SETUP" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  split; [lazymatch goal with |- getr _ ?k = _ =>
             symex_reg HR (k : reg) as A; rewrite A;
             first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-C2SETUP" k G end; fail ]
           end|].
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|].
  split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.

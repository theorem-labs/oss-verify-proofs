(* reloc14 00da8f7f5be18dcb9215fe7f2599139a *)
(* unit-d            (ZC on ASan, W5): uncompress2's straight-line pieces after inflateInit_ (+0x210 ..), on the dsl
   ASan image: ZcCLoopA1 at uncompress2's copy. S = the stream (s7), s4 = the output (dest or buf), s10 = the shadow
   base then max.
   - u2_fail: inflateInit_ failed (a0 <> 0): to the epilogue (+0x214);
   - u2_setup: inflateInit_ succeeded: next_out's shadow check, next_out = s4, avail_out = 0, s10 = max ([a1115]),
     then to the out-refill (+0x33c). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcC2EntA2 ZcU2EpiA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* zlib 1.4 (      ,           ): uncompress2_z after inflateInit_ (+0x1d4). A failure code falls into the epilogue
   (+0x1d8) past a beqz that is not taken, as at 1.3.1. The success path is out of line at [a1115] (+0x354): it reads
   dest back from the frame word FA + 24 (twice; FA = s1 and that cell are new premises), tests dest | left <> 0
   (taken under 0 < dst; s3 = left a new premise), checks the shadow byte of stream + 24, stores next_out = dest and
   avail_out = 0, and builds the cap in s6 (x22; 1.3.1: s10, which keeps the shadow base now); the out-refill is at
   +0x3b0 ([a1115]). *)
Definition pcz_u2ii_r : Z := (addr! (AddrA.f_uncompress2_z + 0x1d4)).
Definition pcz_u2out : Z := (addr! (AddrA.f_uncompress2_z + 0x3b0)).
(** max = [a1115], as uncompress2 builds it (li a1,-1; srli s10,a1,32) *)
Definition U2MAXZ : Z := 4294967295.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition u2F_C : cfg := CFG [] [] [] [pcz_u2rel] [].
Definition u2S_C : cfg := CFG [] [] [] [pcz_u2out] [].

(** inflateInit_ failed: straight to the epilogue *)
Lemma u2_fail : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (rc : Z),
  getr R 10 = zw rc -> 0 <= rc < 2 ^ 64 -> rc <> 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ii_r) M s6a_rom) (mkst R' (zw pcz_u2rel) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R rc H10 Hrc Hnz.
  unfold pcz_u2ii_r, pcz_u2rel. symex_pc_lit.
  symexF s6a_segs u2F_C 4%nat [false] (@nil (option expr))
    [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
    NoRegions [rc] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x1d4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (rewrite bv_eqb_lit0_ne; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2FAIL" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** inflateInit_ succeeded: next_out's check, next_out / avail_out, s10 = max, then the out-refill *)
Lemma u2_setup : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S out FA lf : Z),
  getr R 10 = zw 0 -> getr R 23 = zw S -> getr R 26 = zw SHB -> getr R 9 = zw FA -> getr R 19 = zw lf ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 < out < 2 ^ 47 ->
  AddrA.img_hi <= FA -> FA + 32 <= 2 ^ 47 -> 0 <= lf < 2 ^ 63 ->
  (S + 36 <= FA + 24 \/ FA + 32 <= S + 24) ->
  cell s6a_segs M ((S + 24) / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (FA + 24) 8 out ->
  (forall x : word, S + 24 <= bv_unsigned x < S + 36 -> M x <> None) ->
  rng RNG (S + 24) 12 -> rng RNG ((S + 24) / 2 ^ 3 + 2147450880) 1 -> rng RNG (FA + 24) 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ii_r) M s6a_rom) (mkst R' (zw pcz_u2out) M' s6a_rom)
    /\ getr R' 22 = zw U2MAXZ
    /\ (forall q, reg_in q [10; 11; 22]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 24) 8 out /\ cell s6a_segs M' (S + 32) 4 0
    /\ agree_out [(S + 24, 12)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S out FA lf H10 H23 H26 H9 H19 HS HS2 HS8 Hout HFA HFA2 Hlf DSF CSH CFA WS Rs Rsh Rfa.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (SD : 0 <= (S + 24) / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold SHB in H26.
  unfold pcz_u2ii_r, pcz_u2out. symex_pc_lit.
  symexF s6a_segs u2S_C 20%nat [true; true; false; true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 33%nat)]
    [(10, ELit 0); (23, EVar 32%nat); (26, ELit 2147450880); (9, EVar 34%nat); (19, EVar 35%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 63)]
    NoRegions [S; out; FA; lf] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x1d4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  (* zlib 1.4: dest | left <> 0 because dest <> 0 *)
  all: try (lazymatch goal with |- Z.lor _ _ <> 0 => idtac end; intro HX; apply Z.lor_eq_0_iff in HX; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2SETUP" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  split; [lazymatch goal with |- getr _ ?k = _ =>
             symex_reg HR (k : reg) as A; rewrite A;
             first [ reflexivity | f_equal; lia | apply bv_eq; vm_compute; reflexivity
                   | match goal with |- ?G => idtac "REG-U2SETUP" k G end; fail ]
           end|].
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|].
  split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.

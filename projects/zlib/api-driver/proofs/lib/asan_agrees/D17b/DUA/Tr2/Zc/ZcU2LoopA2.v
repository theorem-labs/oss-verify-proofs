(* reloc14 1aecc777eb6e5ef80210f3821ca1e91e *)
(* unit-d            (ZC on ASan, W5): uncompress2's loop pieces on the dsl ASan image (S = the stream in s7, left in
   s11, len in s2, max in s10, the output pointer in s4); ZcCLoopA2's at uncompress2's copy:
   - from the out-refill (+0x33c): avail_out := min(left, max), then to inflate's entry by the in-refill (ra = +0x378)
     or straight (ra = +0x334);
   - from the loop head (+0x320): the same two;
   - after inflate (ra +0x334 / +0x378): Z_OK goes back to the out-refill or to the head on avail_out; else to the exit;
   - the exit (+0x428): sourceLen's shadow check, *sourceLen -= len + avail_in, then *destLen's shadow check and
     *destLen = total_out (s4 <> buf) or left := 1 on (total_out <> 0 && err = Z_BUF_ERROR) (s4 = buf), then
     inflateEnd's call (ra = +0x48c);
   - the result (+0x48c .. +0x214): Z_NEED_DICT -> Z_DATA_ERROR, Z_STREAM_END -> Z_OK, Z_BUF_ERROR with
     left + avail_out <> 0 -> Z_DATA_ERROR, else err (as 64-bit words). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcC2EntA2 ZcU2EpiA ZcU2LoopA1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition pcz_u2head : Z := (addr! (AddrA.f_uncompress2_z + 0x394)).
Definition pcz_u2r1 : Z := (addr! (AddrA.f_uncompress2_z + 0x3a8)).
Definition pcz_u2r2 : Z := (addr! (AddrA.f_uncompress2_z + 0x3ec)).
(* zlib 1.4 (      ,           ): the loop of uncompress2_z ([a1115] .. [a1115]): the 1.3.1 pieces at new offsets
   (head + 0x394, the two inflate returns + 0x3a8 / + 0x3ec, the out-refill + 0x3b0, the exit + 0x3fc, inflateEnd's
   return + 0x448) with other registers: left in s3 (x19; 1.3.1: s11), len in s11 (x27; 1.3.1: s2), the cap in s6
   (x22; 1.3.1: s10). The stream stays in s7. *)
Definition pcz_u2exit : Z := (addr! (AddrA.f_uncompress2_z + 0x3fc)).
Definition pcz_u2ier : Z := (addr! (AddrA.f_uncompress2_z + 0x448)).
Definition pcz_infl : Z := AddrA.f_inflate.
Definition pcz_iend : Z := AddrA.f_inflateEnd.

(** the result as uncompress2 computes it on the 64-bit err [ev] (sign-extended int), left and avail_out *)
Definition u2_rcZ (ev lf ao : Z) : Z :=
  if ev =? 2 then 2 ^ 64 - 3
  else if ev =? 1 then 0
  else if ev =? 2 ^ 64 - 5 then (if (lf + ao) mod 2 ^ 64 =? 0 then ev else 2 ^ 64 - 3)
  else ev.

Local Tactic Notation "regs_out" ident(H) int_or_var(k) :=
  do k (split; [lazymatch goal with |- getr _ ?r = _ =>
                   let A := fresh "A" in symex_reg H (r : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | f_equal; repeat match goal with
                                           | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
                                           | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
                                           end; lia
                         | match goal with |- ?G => idtac "REG-U2LOOP" r G end; fail ]
                 end|]).
Local Ltac keep_out H := first [exact H | intros q Hq; apply H; eapply reg_in_sub; [| exact Hq]; reflexivity].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition u2I_C : cfg := CFG [] [] [] [pcz_infl] [].
Definition u2H_C : cfg := CFG [] [] [] [pcz_u2out; pcz_u2head] [].
Definition u2X_C2 : cfg := CFG [] [] [] [pcz_u2exit] [].
Definition u2E_C : cfg := CFG [] [] [] [pcz_iend] [].
Definition u2R_C : cfg := CFG [] [] [] [pcz_u2rel] [].

(** the out-refill, avail_in = 0: the in-refill, inflate(S, 0) from site 2 *)
Lemma u2_rout_in : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S lf ln : Z),
  getr R 19 = zw lf -> getr R 22 = zw U2MAXZ -> getr R 27 = zw ln -> getr R 23 = zw S ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= lf < 2 ^ 31 -> 0 <= ln < 2 ^ 31 ->
  cell s6a_segs M (S + 8) 4 0 ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) -> rng RNG S 40 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2out) M s6a_rom) (mkst R' (zw pcz_infl) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2r2 /\ getr R' 10 = zw S /\ getr R' 11 = zw 0 /\ getr R' 27 = zw 0 /\ getr R' 19 = zw 0
    /\ (forall q, reg_in q [1; 10; 11; 19; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 32) 4 lf /\ cell s6a_segs M' (S + 8) 4 ln
    /\ agree_out [(S + 8, 4); (S + 32, 4)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S lf ln H27 H26 H18 H23 HS HS2 HS8 Hlf Hln CI WS Rs.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcz_u2out, pcz_infl, U2MAXZ in *. symex_pc_lit.
  symexF s6a_segs u2I_C 20%nat [true; false; true] [RVal (ELit 0)]
    [(19, EVar 32%nat); (22, ELit 4294967295); (27, EVar 33%nat); (23, EVar 34%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 31); (34%nat, 2 ^ 47)]
    NoRegions [lf; ln; S] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x3b0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2ROUTIN" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 5. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** the out-refill, avail_in <> 0: inflate(S, 0) from site 1 *)
Lemma u2_rout_s1 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S lf ai : Z),
  getr R 19 = zw lf -> getr R 22 = zw U2MAXZ -> getr R 23 = zw S ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= lf < 2 ^ 31 -> 0 < ai < 2 ^ 31 ->
  cell s6a_segs M (S + 8) 4 ai ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) -> rng RNG S 40 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2out) M s6a_rom) (mkst R' (zw pcz_infl) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2r1 /\ getr R' 10 = zw S /\ getr R' 11 = zw 0 /\ getr R' 19 = zw 0
    /\ (forall q, reg_in q [1; 10; 11; 19]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 32) 4 lf
    /\ agree_out [(S + 32, 4)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S lf ai H27 H26 H23 HS HS2 HS8 Hlf Hai CI WS Rs.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcz_u2out, pcz_infl, U2MAXZ in *. symex_pc_lit.
  symexF s6a_segs u2I_C 20%nat [true; true] [RVal (EVar 34%nat)]
    [(19, EVar 32%nat); (22, ELit 4294967295); (23, EVar 33%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 47); (34%nat, 2 ^ 31)]
    NoRegions [lf; S; ai] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x3b0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2ROUTS1" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** the loop head, avail_in = 0: the in-refill, inflate(S, 0) from site 2 *)
Lemma u2_head_in : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S ln : Z),
  getr R 22 = zw U2MAXZ -> getr R 27 = zw ln -> getr R 23 = zw S ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= ln < 2 ^ 31 ->
  cell s6a_segs M (S + 8) 4 0 ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) -> rng RNG S 40 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2head) M s6a_rom) (mkst R' (zw pcz_infl) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2r2 /\ getr R' 10 = zw S /\ getr R' 11 = zw 0 /\ getr R' 27 = zw 0
    /\ (forall q, reg_in q [1; 10; 11; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 8) 4 ln
    /\ agree_out [(S + 8, 4)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S ln H26 H18 H23 HS HS2 HS8 Hln CI WS Rs.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcz_u2head, pcz_infl, U2MAXZ in *. symex_pc_lit.
  symexF s6a_segs u2I_C 20%nat [true; true] [RVal (ELit 0)]
    [(22, ELit 4294967295); (27, EVar 32%nat); (23, EVar 33%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 47)]
    NoRegions [ln; S] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x394))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2HEADIN" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** the loop head, avail_in <> 0: inflate(S, 0) from site 1 *)
Lemma u2_head_s1 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S ai : Z),
  getr R 23 = zw S ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 < ai < 2 ^ 31 ->
  cell s6a_segs M (S + 8) 4 ai -> rng RNG S 40 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_u2head) M s6a_rom) (mkst R' (zw pcz_infl) M s6a_rom)
    /\ getr R' 1 = zw pcz_u2r1 /\ getr R' 10 = zw S /\ getr R' 11 = zw 0
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R S ai H23 HS HS2 HS8 Hai CI Rs.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcz_u2head, pcz_infl in *. symex_pc_lit.
  symexF s6a_segs u2I_C 12%nat [false] [RVal (EVar 33%nat)]
    [(23, EVar 32%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 31)]
    NoRegions [S; ai] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x394))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2HEADS1" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  regs_out HR 3. keep_out Hfr.
Qed.

(** after inflate returned Z_OK at site 1 / site 2: back to the out-refill (avail_out = 0) or to the head *)
Lemma u2_ret_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S ao : Z) (site : Z),
  (site = pcz_u2r1 \/ site = pcz_u2r2) ->
  getr R 10 = zw 0 -> getr R 23 = zw S ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= ao < 2 ^ 31 ->
  cell s6a_segs M (S + 32) 4 ao -> rng RNG S 40 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw site) M s6a_rom)
                 (mkst R' (zw (if ao =? 0 then pcz_u2out else pcz_u2head)) M s6a_rom)
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R S ao site Hsite H10 H23 HS HS2 HS8 Hao CO Rs.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  destruct (Z.eqb_spec ao 0) as [-> | Hnz]; destruct Hsite as [-> | ->].
  - unfold pcz_u2r1, pcz_u2out. symex_pc_lit.
    symexF s6a_segs u2H_C 8%nat [true; false] [RVal (ELit 0)]
      [(10, ELit 0); (23, EVar 32%nat)] [(32%nat, 2 ^ 47)]
      NoRegions [S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x3a8))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RET1" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
  - unfold pcz_u2r2, pcz_u2out. symex_pc_lit.
    symexF s6a_segs u2H_C 8%nat [false; false] [RVal (ELit 0)]
      [(10, ELit 0); (23, EVar 32%nat)] [(32%nat, 2 ^ 47)]
      NoRegions [S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x3ec))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RET2" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
  - unfold pcz_u2r1, pcz_u2head. symex_pc_lit.
    symexF s6a_segs u2H_C 8%nat [true; true] [RVal (EVar 33%nat)]
      [(10, ELit 0); (23, EVar 32%nat)] [(32%nat, 2 ^ 47); (33%nat, 2 ^ 31)]
      NoRegions [S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x3a8))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RET3" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
  - unfold pcz_u2r2, pcz_u2head. symex_pc_lit.
    symexF s6a_segs u2H_C 8%nat [false; true] [RVal (EVar 33%nat)]
      [(10, ELit 0); (23, EVar 32%nat)] [(32%nat, 2 ^ 47); (33%nat, 2 ^ 31)]
      NoRegions [S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x3ec))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RET4" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
Qed.

(** after inflate returned an error or Z_STREAM_END at site 1 / site 2: to the exit *)
Lemma u2_ret_err : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (e : Z) (site : Z),
  (site = pcz_u2r1 \/ site = pcz_u2r2) ->
  getr R 10 = zw e -> 0 <= e < 2 ^ 64 -> e <> 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw site) M s6a_rom) (mkst R' (zw pcz_u2exit) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R e site Hsite H10 He Hnz.
  destruct Hsite as [-> | ->].
  - unfold pcz_u2r1, pcz_u2exit. symex_pc_lit.
    symexF s6a_segs u2X_C2 4%nat [false] (@nil (option expr))
      [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [e] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x3a8))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite bv_eqb_lit0_ne; lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2ERR1" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. intros q. apply Hfr. reflexivity.
  - unfold pcz_u2r2, pcz_u2exit. symex_pc_lit.
    symexF s6a_segs u2X_C2 4%nat [true] (@nil (option expr))
      [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [e] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x3ec))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite bv_eqb_lit0_ne; lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2ERR2" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. intros q. apply Hfr. reflexivity.
Qed.
End FXG.

(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require Import ZcKitA ZcC2EntA1 ZcC2EntA2 ZcC2EpiA ZcC2LoopA1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition pcz_c2head : Z := (addr! (AddrAS.f_compress2_z + 0x1e4)).
Definition pcz_c2r1 : Z := (addr! (AddrAS.f_compress2_z + 0x1fc)).
Definition pcz_c2r2 : Z := (addr! (AddrAS.f_compress2_z + 0x244)).
Definition pcz_c2exit : Z := (addr! (AddrAS.f_compress2_z + 0x254)).
Definition pcz_c2der : Z := (addr! (AddrAS.f_compress2_z + 0x278)).
Definition pcz_defl : Z := AddrAS.f_deflate.
Definition pcz_dend : Z := AddrAS.f_deflateEnd.

 
Definition c2_flush (sl : Z) : Z := if sl =? 0 then 4 else 0.

Local Tactic Notation "regs_out" ident(H) int_or_var(k) :=
  do k (split; [lazymatch goal with |- getr _ ?r = _ =>
                   let A := fresh "A" in symex_reg H (r : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | f_equal; repeat match goal with
                                           | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
                                           | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
                                           end; lia
                         | match goal with |- ?G => idtac "REG-C2LOOP" r G end; fail ]
                 end|]).
Local Ltac keep_out H := first [exact H | intros q Hq; apply H; eapply reg_in_sub; [| exact Hq]; reflexivity].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition c2D_C : cfg := CFG [] [] [] [pcz_defl] [].
Definition c2H_C : cfg := CFG [] [] [] [pcz_c2out; pcz_c2head] [].
Definition c2X_C2 : cfg := CFG [] [] [] [pcz_c2exit] [].
Definition c2E_C : cfg := CFG [] [] [] [pcz_dend] [].
Definition c2R_C : cfg := CFG [] [] [] [pcz_c2rel] [].

 
Lemma c2_rout_in : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S lf sl : Z),
  getr R 21 = zw lf -> getr R 22 = zw C2MAXZ -> getr R 20 = zw sl -> getr R 24 = zw S ->
  AddrAS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= lf < 2 ^ 31 -> 0 <= sl < 2 ^ 31 ->
  cell s6a_segs M (S + 8) 4 0 ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) -> rng RNG S 40 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2out) M s6a_rom) (mkst R' (zw pcz_defl) M' s6a_rom)
    /\ getr R' 1 = zw pcz_c2r2 /\ getr R' 10 = zw S /\ getr R' 11 = zw 4 /\ getr R' 20 = zw 0 /\ getr R' 21 = zw 0
    /\ (forall q, reg_in q [1; 10; 11; 20; 21]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 32) 4 lf /\ cell s6a_segs M' (S + 8) 4 sl
    /\ agree_out [(S + 8, 4); (S + 32, 4)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S lf sl H21 H22 H20 H24 HS HS2 HS8 Hlf Hsl CI WS Rs.
  let eiw := eval vm_compute in (AddrAS.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrAS.img_hi) by (vm_compute; reflexivity).
  unfold pcz_c2out, pcz_defl, C2MAXZ in *. symex_pc_lit.
  symexF s6a_segs c2D_C 20%nat [true; false; true] [RVal (ELit 0)]
    [(21, EVar 32%nat); (22, ELit 4294967295); (20, EVar 33%nat); (24, EVar 34%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 31); (34%nat, 2 ^ 47)]
    NoRegions [lf; sl; S] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x204))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ROUTIN" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 5. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

 
Lemma c2_rout_s1 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S lf sl ai : Z),
  getr R 21 = zw lf -> getr R 22 = zw C2MAXZ -> getr R 20 = zw sl -> getr R 24 = zw S ->
  AddrAS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= lf < 2 ^ 31 -> 0 <= sl < 2 ^ 31 -> 0 < ai < 2 ^ 31 ->
  cell s6a_segs M (S + 8) 4 ai ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) -> rng RNG S 40 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2out) M s6a_rom) (mkst R' (zw pcz_defl) M' s6a_rom)
    /\ getr R' 1 = zw pcz_c2r1 /\ getr R' 10 = zw S /\ getr R' 11 = zw (c2_flush sl) /\ getr R' 21 = zw 0
    /\ (forall q, reg_in q [1; 10; 11; 21]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 32) 4 lf
    /\ agree_out [(S + 32, 4)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S lf sl ai H21 H22 H20 H24 HS HS2 HS8 Hlf Hsl Hai CI WS Rs.
  let eiw := eval vm_compute in (AddrAS.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrAS.img_hi) by (vm_compute; reflexivity).
  unfold pcz_c2out, pcz_defl, C2MAXZ, c2_flush in *. symex_pc_lit.
  symexF s6a_segs c2D_C 20%nat [true; true] [RVal (EVar 35%nat)]
    [(21, EVar 32%nat); (22, ELit 4294967295); (20, EVar 33%nat); (24, EVar 34%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 31); (34%nat, 2 ^ 47); (35%nat, 2 ^ 31)]
    NoRegions [lf; sl; S; ai] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x204))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ROUTS1" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

 
Lemma c2_head_in : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S sl : Z),
  getr R 22 = zw C2MAXZ -> getr R 20 = zw sl -> getr R 24 = zw S ->
  AddrAS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= sl < 2 ^ 31 ->
  cell s6a_segs M (S + 8) 4 0 ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) -> rng RNG S 40 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2head) M s6a_rom) (mkst R' (zw pcz_defl) M' s6a_rom)
    /\ getr R' 1 = zw pcz_c2r2 /\ getr R' 10 = zw S /\ getr R' 11 = zw 4 /\ getr R' 20 = zw 0
    /\ (forall q, reg_in q [1; 10; 11; 20]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 8) 4 sl
    /\ agree_out [(S + 8, 4)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S sl H22 H20 H24 HS HS2 HS8 Hsl CI WS Rs.
  let eiw := eval vm_compute in (AddrAS.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrAS.img_hi) by (vm_compute; reflexivity).
  unfold pcz_c2head, pcz_defl, C2MAXZ in *. symex_pc_lit.
  symexF s6a_segs c2D_C 20%nat [true; true] [RVal (ELit 0)]
    [(22, ELit 4294967295); (20, EVar 32%nat); (24, EVar 33%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 47)]
    NoRegions [sl; S] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x1e4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HEADIN" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

 
Lemma c2_head_s1 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S sl ai : Z),
  getr R 20 = zw sl -> getr R 24 = zw S ->
  AddrAS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= sl < 2 ^ 31 -> 0 < ai < 2 ^ 31 ->
  cell s6a_segs M (S + 8) 4 ai -> rng RNG S 40 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_c2head) M s6a_rom) (mkst R' (zw pcz_defl) M s6a_rom)
    /\ getr R' 1 = zw pcz_c2r1 /\ getr R' 10 = zw S /\ getr R' 11 = zw (c2_flush sl)
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R S sl ai H20 H24 HS HS2 HS8 Hsl Hai CI Rs.
  let eiw := eval vm_compute in (AddrAS.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrAS.img_hi) by (vm_compute; reflexivity).
  unfold pcz_c2head, pcz_defl, c2_flush in *. symex_pc_lit.
  symexF s6a_segs c2D_C 12%nat [false] [RVal (EVar 34%nat)]
    [(20, EVar 32%nat); (24, EVar 33%nat)]
    [(32%nat, 2 ^ 31); (33%nat, 2 ^ 47); (34%nat, 2 ^ 31)]
    NoRegions [sl; S; ai] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x1e4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HEADS1" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  regs_out HR 3. keep_out Hfr.
Qed.

 
Lemma c2_ret_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S ao : Z) (site : Z),
  (site = pcz_c2r1 \/ site = pcz_c2r2) ->
  getr R 10 = zw 0 -> getr R 24 = zw S ->
  AddrAS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 <= ao < 2 ^ 31 ->
  cell s6a_segs M (S + 32) 4 ao -> rng RNG S 40 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw site) M s6a_rom)
                 (mkst R' (zw (if ao =? 0 then pcz_c2out else pcz_c2head)) M s6a_rom)
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R S ao site Hsite H10 H24 HS HS2 HS8 Hao CO Rs.
  let eiw := eval vm_compute in (AddrAS.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrAS.img_hi) by (vm_compute; reflexivity).
  destruct (Z.eqb_spec ao 0) as [-> | Hnz]; destruct Hsite as [-> | ->].
  - unfold pcz_c2r1, pcz_c2out. symex_pc_lit.
    symexF s6a_segs c2H_C 8%nat [true; false] [RVal (ELit 0)]
      [(10, ELit 0); (24, EVar 32%nat)] [(32%nat, 2 ^ 47)]
      NoRegions [S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x1fc))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RET1" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
  - unfold pcz_c2r2, pcz_c2out. symex_pc_lit.
    symexF s6a_segs c2H_C 8%nat [false; false] [RVal (ELit 0)]
      [(10, ELit 0); (24, EVar 32%nat)] [(32%nat, 2 ^ 47)]
      NoRegions [S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x244))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RET2" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
  - unfold pcz_c2r1, pcz_c2head. symex_pc_lit.
    symexF s6a_segs c2H_C 8%nat [true; true] [RVal (EVar 33%nat)]
      [(10, ELit 0); (24, EVar 32%nat)] [(32%nat, 2 ^ 47); (33%nat, 2 ^ 31)]
      NoRegions [S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x1fc))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RET3" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
  - unfold pcz_c2r2, pcz_c2head. symex_pc_lit.
    symexF s6a_segs c2H_C 8%nat [false; true] [RVal (EVar 33%nat)]
      [(10, ELit 0); (24, EVar 32%nat)] [(32%nat, 2 ^ 47); (33%nat, 2 ^ 31)]
      NoRegions [S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x244))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RET4" G end.
    exists R'. split; [symex_pc_lit; exact Hms| keep_out Hfr].
Qed.

 
Lemma c2_ret_err : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (e : Z) (site : Z),
  (site = pcz_c2r1 \/ site = pcz_c2r2) ->
  getr R 10 = zw e -> 0 <= e < 2 ^ 64 -> e <> 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw site) M s6a_rom) (mkst R' (zw pcz_c2exit) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R e site Hsite H10 He Hnz.
  destruct Hsite as [-> | ->].
  - unfold pcz_c2r1, pcz_c2exit. symex_pc_lit.
    symexF s6a_segs c2X_C2 4%nat [false] (@nil (option expr))
      [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [e] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x1fc))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ERR1" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. intros q. apply Hfr. reflexivity.
  - unfold pcz_c2r2, pcz_c2exit. symex_pc_lit.
    symexF s6a_segs c2X_C2 4%nat [true] (@nil (option expr))
      [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [e] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x244))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-ERR2" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. intros q. apply Hfr. reflexivity.
Qed.



Lemma c2_exit : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S dlc e FA no dst : Z),
  getr R 10 = zw e -> getr R 24 = zw S -> getr R 19 = zw dlc -> getr R 27 = zw (dlc / 2 ^ 3 + 2147450880) ->
  getr R 9 = zw FA ->
  AddrAS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> AddrAS.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 ->
  AddrAS.img_hi <= FA -> FA + 32 <= 2 ^ 47 ->
  0 <= e < 2 ^ 64 -> 0 <= dst <= no -> no < 2 ^ 64 ->
  (S + 32 <= dlc \/ dlc + 8 <= S + 24) -> (FA + 32 <= dlc \/ dlc + 8 <= FA + 24) ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (S + 24) 8 no -> cell s6a_segs M (FA + 24) 8 dst ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG (S + 24) 8 -> rng RNG (FA + 24) 8 -> rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2exit) M s6a_rom) (mkst R' (zw pcz_dend) M' s6a_rom)
    /\ getr R' 1 = zw pcz_c2der /\ getr R' 10 = zw S /\ getr R' 20 = zw e
    /\ (forall q, reg_in q [1; 10; 11; 20]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' dlc 8 (no - dst)
    /\ agree_out [(dlc, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S dlc e FA no dst H10 H24 H19 H27 H9 HS HS2 HS8 Hd Hd2 Hd8 HFA HFA2 He Hdn Hno DSD DFD CSd CN CDF WD
    Rt Rf Rd Rds.
  let eiw := eval vm_compute in (AddrAS.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrAS.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrAS.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcz_c2exit, pcz_dend. symex_pc_lit.
  symexF s6a_segs c2E_C 12%nat [false] [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(10, EVar 32%nat); (24, EVar 33%nat); (19, EVar 34%nat); (27, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880));
     (9, EVar 35%nat)]
    [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64)]
    NoRegions [e; S; dlc; FA; no; dst] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x254))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EXIT" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 3. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

 
Lemma c2_rc : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (e : Z),
  getr R 20 = zw e -> 0 <= e < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_c2der) M s6a_rom) (mkst R' (zw pcz_c2rel) M s6a_rom)
    /\ getr R' 10 = zw (if e =? 1 then 0 else e)
    /\ (forall q, reg_in q [10]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R e H20 He.
  unfold pcz_c2der, pcz_c2rel. symex_pc_lit.
  symexF s6a_segs c2R_C 8%nat (@nil bool) (@nil (option expr))
    [(20, EVar 32%nat)] [(32%nat, 2 ^ 64)]
    NoRegions [e] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_compress2_z + 0x278))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-RC" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [| keep_out Hfr].
  symex_reg HR (10%bv : reg) as A. rewrite A.
  destruct (Z.eqb_spec e 1) as [-> | Hne]; [reflexivity|].
  f_equal.
  replace ((e + -1) mod 2 ^ 64 <? 1) with false.
  2: { symmetry. apply Z.ltb_ge. destruct (Z.eq_dec e 0) as [-> | H0].
       - change ((0 + -1) mod 2 ^ 64) with 18446744073709551615. lia.
       - rewrite Z.mod_small by lia. lia. }
  change (if false then 1 else 0) with 0.
  replace (szwrap 32 (0 + -1)) with (-1) by (vm_compute; reflexivity).
  apply Z.land_m1_l.
Qed.
End FXG.

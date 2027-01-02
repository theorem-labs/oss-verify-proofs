(*            (shared C5               , rules               ):                              ,                 11-15 text                       (     donor: the UNREPLAYED copy                                                            , md5                                 ,                                 row; statements equal to the       11-15 text's by that table and by name with                            ; a tactic text only: every proof rebuilt on r2 from zero over      ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzTmA1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): TIME over the relation, part 1: the walks of TIME's code (S17
   listing h2/infl-A17.off), no record:
   - itm_skip / itm_head: the arm (+0x82c), bits > 31 on to +0x838, else the NEEDBITS(32) loop's entry (+0x2218: a1 =
     a3 = next, a4 = bits) to its head (+0x2224);
   - itm_step_h / itm_step_e: one byte at the head, back to it (old bits <= 23) or on to +0x838; itm_dry: have = 0, to
     the leave entry +0x4998 (OS's, InflGzOsA1.ios_leave);
   - itm_t0: +0x838 with head = NULL to +0x86c;
   - itm_hc_off / itm_hc_w0 / itm_hc_on: +0x86c, the header crc test to +0x93c, or to crc32(check, hbuf, 4) (frame
     16 := ra, hbuf := hold's four bytes, ra := +0x908); itm_hc_ret: crc32's return, check := it, to +0x93c;
   - itm_mode: +0x93c, bits := 0, hold := 0, mode := OS (slot 488 - 26), into OS's loop entry +0x95c.
   zlib 1.4 (mmap-port           , against t1/mg-asan14-inflate.dis): bits > 31 and the loop's exit stop at +0x82c
   (itm_X), the `ld a1, 504(s1)` that starts the head test; itm_t0 reads frame 504 = (S + 56) >> 3 (the 1.3.1 text
   had x22) and loads a3 := frame 384 = S + 16, which the crc test then uses (no frame 384 read there); CRC4 saves
   nothing in frame 16: a3 := &check, s3 := its shadow address, s6 := t4 (left), s4 := a3, ra links the call, and
   the return's reloads end `mv t4, s6`. Each rewritten lemma names its premises with `Proof using`. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzOsA2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflGzTmA1 () := KReplay.lz_vm "#$=GC47Corelib4Init5Logic3notI!s?72eq00!s@,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z4landK!sb?2!sD=8positive!sKI3!t6@1C;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr27LayoutA8amem_rng!tbG1C<!tDa3J6A;InflA_Tab1aBia_shadow_of_range!wC<3add!sC<>pow_pos_nonneg!sN<2lt!sB>!tK>pow!ye84True!yI>:pow!tc'4!sJ&9micromega9SatDivModCZ_mod!sP&!u<C6modulo!swCdiv!swJ3divK!uU19Datatypes4list01I!t<5:ZM!s1';!sx%!y&$!|n/!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t[F7!#5?=N!t/>6option02!uCI3!tXE3!xz<8B!v|&!sH6!{k-CZ!sT$Checker_sou!#8}-!#9{11!yq=bool00K!sFA1!tZA=!tZ0!sR6!|a&4f!{L5!#<1%and00!#9_cShadowA3SHB!srk9!#9&'!#>:76eq_ind!#:KcD6A9!t@%Sym=!#:F+!#6'4!vO-1!#6c;7div_pos!~MF3!#5w?!t1=Bdiv_lt_upper_b!z>%!t<D6!|%E5!#B&8or!#;A=3mul!#@5j:HIGHMEM_LO!wA,5Lists7ListDef6Forall02I9!tBT2E16SymEx28sideco!{`$!snac_denot!zDg6Segs6a8s6a_segs!thY9!th%Tac3mkEC!#3d:3app!#>JA2!tOc6NoVal!u>d2F0!v%dF0'K!yGi5!snY:!sn%Expr4expr0:!snj!#<%<3nat!sEC1!tTj1!v|j1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX'!#</?2!uXj6!uXj3!sn`6region!#Nbe!#;=/6sh0_r!#>_82ex00I45stdpp9bitvector;definitions2bv!#J+=!#CI&0C8!u&T8PropExec3rdnC!x8c2zw!sjeed!#F'C1C!{+:?!s<26BvBase=bytes_le_to_Z!#:0YMemRel<cell_read_at!#An78!#An$_r!#GxH!#?m<6of_na!#Sp<9mod_small!#En5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vE9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#7y?!#C1<7add_0!xg8!#U::!#N5D5Psatz!#E47!sO82!tLN1!#GG?3!#DRB1!#Cb_9scs!#Cc%!#?da=!t^%_o!{H%!#5\]4getrK!#72C1!#L#7!#][$1!uDc7pins_ok!#R7<prod00I!#<fh!#S#=!t6$1!#7xdvv!v2c8vb_go!#Fje8f!soj7rg!so$I!#?Tf!#M;`7flat_ok!#KR<snd!t0`6sok!t/@fst!#=%J>Riscv!sE+8store_ok!#;M<to!#;M?3sub!x<c>symex_!tZ'!#C-2Peano2l!#hp54Znat5Nat2Z6inj_leC!#3D?;bv_unsigned!#:&A7!#=L%!{Yd!zh&!{YW4LibA5ExecF6acc_in!ska<rng_acc_litZ!#[%@mo!#nf<=mod_pos!#Z:$!sMAneg!sM25!#>Y$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#7B;:comparis!~4$!uW<!sL%e!#=AM3!#>>J4!#\u=3Pol!#:[-!#ui5!t6L5!sOK7!#^zE7!#M075False!#5tZ7!{h%F7accs_ok!sla8run_accs!#wcf:InflGzOsA18iosCRC_C!~Ec4RVal!skc;entry_state!#8<;6length!vna<symexF!#lL$!#`lm7s6a_rom!#U\_9sym!u{%!#Z_k3!#>g`s!w_$00K!slg1I!v;j!#@F`3runC!#\}?7Prelude5bvmap!#A[`reg!~d]!v_+_r!#g_e6reg!#<9X!#EY0changed!sndsr_pins!v9`5sr_i!#E<ainv_ok!z[V!#?H,7mstepsF!#^L`4mkst!uC`4s_pc!sh`9mem!#R~^!w_+_log!v'V7CatExec6wbytes!#_YRZ_to_le_!sc$!$88=N00!#GY@5bv_eq!sJA4BvWf!#~b9x01!#`6;tra!{^b6sr_getC=!zsU!#>T9TmA13FXG5itm_C!t#{K".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (* CLASS A (              ,                             ): text-local *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
(*      (           ): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.

Definition itm_A : Z := (addr! (AddrA.f_inflate + 0x820)).
Definition itm_X : Z := (addr! (AddrA.f_inflate + 0x82c)).
Definition itm_H : Z := (addr! (AddrA.f_inflate + 0x2188)).
Definition itm_C : Z := (addr! (AddrA.f_inflate + 0x868)).
Definition itm_F : Z := (addr! (AddrA.f_inflate + 0x920)).
Definition itm_K : Z := (addr! (AddrA.f_inflate + 0x8f4)).
Definition itmX_C : cfg := CFG [] [] [] [itm_X] [].
Definition itmH_C : cfg := CFG [] [] [] [itm_H] [].
Definition itmC_C : cfg := CFG [] [] [] [itm_C] [].
Definition itmF_C : cfg := CFG [] [] [] [itm_F] [].
Definition itmQ_C : cfg := CFG [] [] [] [ios_Q] [].

(** +0x82c: bits > 31 *)
Lemma itm_skip : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (bits : Z),
  getr R 19 = zw bits -> 32 <= bits < 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw itm_A) M s6a_rom) (mkst R' (zw itm_X) M s6a_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R bits H19 Hb. unfold itm_A, itm_X.
  symexF s6a_segs itmX_C 10%nat [true] (@nil (option expr)) [(19, EVar 32%nat)] [(32%nat, 64)]
    NoRegions [bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x820))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMSK" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMSK" T end; fail]|].
  fr_done Hfr.
Qed.

(** +0x82c: bits <= 31, to the loop's head with a1 = a3 = next, a4 = bits *)
Lemma itm_head : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (bits x : Z),
  getr R 19 = zw bits -> getr R 26 = zw x -> 0 <= bits <= 31 -> 0 <= x < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw itm_A) M s6a_rom) (mkst R' (zw itm_H) M s6a_rom)
    /\ getr R' 11 = zw x /\ getr R' 13 = zw x /\ getr R' 14 = zw bits
    /\ (forall q, reg_in q [11; 13; 14]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R bits x H19 H21 Hb Hx. unfold itm_A, itm_H.
  symexF s6a_segs itmH_C 10%nat [false] (@nil (option expr)) [(19, EVar 32%nat); (26, EVar 33%nat)]
    [(32%nat, 32); (33%nat, 2^64)]
    NoRegions [bits; x] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x820))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMHD" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMHD" T end; fail]|].
  split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
  split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
  fr_done Hfr.
Qed.

(** have = 0 at the head: to the leave entry (+0x4998) *)
Lemma itm_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw itm_H) M s6a_rom) (mkst R' (zw ios_V) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold itm_H, ios_V.
  symexF s6a_segs iosV_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x2188))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMDRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** a trip: next x lies in an input range [P, P + L) with shz shadow; from the head (have <> 0) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H13 : getr R 13 = zw x.
  Hypothesis H14 : getr R 14 = zw bits.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 31.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Variable RNG : footprint.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 31 ltac:(lia) ltac:(lia)) as P31.

  Local Ltac post HR Hfr :=
    split; [rg HR (20%bv : reg) ltac:(first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                             | match goal with |- ?G => idtac "G26" G end; fail])|];
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (13%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 23: back to the head *)
  Lemma itm_step_h : bits <= 23 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_H) M s6a_rom) (mkst R' (zw itm_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb23. pre. unfold itm_H.
    pose proof (Z.pow_le_mono_r 2 bits 23 ltac:(lia) ltac:(lia)) as P23.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs itmH_C 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2188))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMSTH0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMH0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs itmH_C 30%nat [true; true; true; true] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^23); (34%nat, 24); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2188))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMSTH1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMH1" T end; fail]|].
      post HR Hfr.
  Qed.

  (** old bits >= 24: on past the loop to +0x838 *)
  Lemma itm_step_e : 24 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_H) M s6a_rom) (mkst R' (zw itm_X) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb24. pre. unfold itm_H, itm_X.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs itmX_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2188))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMSTE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TME0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs itmX_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x2188))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMSTE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TME1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.

(** +0x82c with head = NULL: frame 504 = (S + 56) >> 3 (the head cell's shadow), the head, a3 := frame 384 = S + 16;
    to +0x868 *)
Section T0.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H31 : getr R 7 = zw (S + 56).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Hypothesis C384 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma itm_t0 : cell s6a_segs M (S + 56) 8 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_X) M s6a_rom) (mkst R' (zw itm_C) M s6a_rom)
      /\ getr R' 13 = zw (S + 16) /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 HFA HS HSa AmS Zs C504 C384 FpF FpS FpSs.
    intros C48. unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48. rewrite shadow_of_div in R48. unfold SHB in R48.
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    unfold itm_X, itm_C.
    symexF s6a_segs itmC_C 10%nat [true; true] [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^45); (35%nat, 2^48)]
      NoRegions [FA; S + 56; (S + 56) / 2 ^ 3; S + 16] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x82c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMT0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMT0" T end; fail]|].
    split; [rg HR (13%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End T0.

(** +0x868: the header crc test (a3 = S + 16 from the head test) *)
Section Hc.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S fb wrap : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis H13 : getr R 13 = zw (S + 16).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hfb : 0 <= fb < 256.
  Hypothesis Hw : 0 <= wrap < 8.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Cfb : cell s6a_segs M (S + 28 + 1) 1 fb.
  Hypothesis Cw : cell s6a_segs M (S + 16) 1 wrap.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    rewrite shadow_of_div in R24, R16; unfold SHB in R24, R16;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB in AmS2;
    assert (D24 : 0 <= (S + 28) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma itm_hc_off : Z.land fb 2 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_C) M s6a_rom) (mkst R' (zw itm_F) M s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof using FA wrap H25 H29 HS HSa Hfb Hw AmS Zs Cfb FpS FpSs.
    intros Hf0. pre. unfold itm_C, itm_F.
    symexF s6a_segs itmF_C 10%nat [true; true] [RVal (ELit 0); RVal (EVar 33%nat)]
      [(28, EVar 32%nat); (21, ELit 2147450880)]
      [(32%nat, 2^48); (33%nat, 256)]
      NoRegions [S + 28; fb] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x868))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc. all: try exact Hf0.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMHCOFF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMHCOFF" T end; fail]|].
    fr_done Hfr.
  Qed.

  Lemma itm_hc_w0 : Z.land fb 2 <> 0 -> Z.land wrap 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_C) M s6a_rom) (mkst R' (zw itm_F) M s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof using FA H25 H29 H13 HS HSa Hfb Hw AmS Zs Cfb Cw FpS FpSs.
    intros Hf1 Hw0. pre. unfold itm_C, itm_F.
    symexF s6a_segs itmF_C 20%nat [true; false; true; true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 35%nat)]
      [(28, EVar 32%nat); (21, ELit 2147450880); (13, EVar 34%nat)]
      [(32%nat, 2^48); (33%nat, 256); (34%nat, 2^48); (35%nat, 8)]
      NoRegions [S + 28; fb; S + 16; wrap] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x868))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc. all: try exact Hf1. all: try exact Hw0.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMHCW0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMHCW0" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** the header crc on (+0x8a8): hbuf := hold's four bytes, a3 := &check (S + 40, frame 392), s3 := its shadow
      address, s6 := t4 (left), s4 := a3, the call crc32(check, hbuf, 4) (`jal` at +0x8f0, ra = +0x8f4) *)
  Variables (NF hold left ck : Z).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 64.
  Hypothesis Hck : 0 <= ck < 2 ^ 64.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HNFa : NF mod 32 = 0.
  Hypothesis DNS : NF + 64 <= S \/ S + 7176 <= NF.
  Hypothesis DNF : NF + 64 <= FA \/ FA + 640 <= NF.
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C56 : cell s6a_segs M (FA + 56) 8 (NF + 32).
  Hypothesis Cck : cell s6a_segs M (S + 40) 8 ck.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 36 -> M y <> None.
  Hypothesis FpN : rng RNG NF 64.
  Hypothesis AmN : LayoutA.amem_rng NF 64.

  Lemma itm_hc_on : Z.land fb 2 <> 0 -> Z.land wrap 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_C) M s6a_rom)
      (mkst R' (zw AddrA.f_crc32)
         (wbytes (wbytes (wbytes (wbytes M (zw (NF + 32)) (Z_to_le_bytes 1 hold)) (zw (NF + 33))
                                 (Z_to_le_bytes 1 (hold / 2 ^ 8)))
                         (zw (NF + 34)) (Z_to_le_bytes 1 (hold / 2 ^ 16)))
                 (zw (NF + 35)) (Z_to_le_bytes 1 (hold / 2 ^ 24))) s6a_rom)
      /\ getr R' 1 = zw itm_K /\ getr R' 10 = zw ck /\ getr R' 11 = zw (NF + 32) /\ getr R' 12 = zw 4
      /\ getr R' 20 = zw (S + 40) /\ getr R' 19 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R' 22 = zw left
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 14; 19; 20; 22]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H29 H13 HFA HFAa HS HSa Hfb Hw DS AmS AmF Zs Cfb Cw FpF FpS FpSs
    H26 H30 Hh Hl Hck HNF HNFa DNS DNF C416 C56 Cck WN FpN AmN.
    ltac2:(KReplay.run1z (kr_t_InflGzTmA1 ()) [] "#1jBp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000S10g000IS11g000cS12g001AS13p,2fbg001_S14g002=S15g002bS16O1O1S17O2g003GS18O3O1Q10Q11Q12Q13p,4wrapQ14Q15!s%$!sZ&9O1S1:O2Q!sZ%p,3AmSg003eS1;p,1S!sY-5g0056S1<!s7+!s%-<!s%$!s|&=O1S1>O1S1?O1S1@O1!s$%S1A!s1,BO2S1Cg005[S1Dg007>S1E!tB+!s`$FO2S1Gg007[S1HQ17!sA$!t7,IO2S1Jg008CS1KQ18Q17O2S1Lg008_S1M!s9$IO2Q!sD$g009;S1N!so$!sb$OO2S1PpB1000!s+%S1QQ!s^&!sq$Rg009XS1Sg00:4S1T!sc%f1O3pB0000i202HapB0120S1UQ1RQ1S!si'!t-$V!t-+!sI$Wg00:XS1Xp,2FA!w#/Q!wV%YO1S1ZO1S1[O1S1\O2S1]!sx%!sY$O2S1^!t0'!sD$_!s4%g00;IS1`!t#&!sA$aO2S1b!uX1cQ!vk,!x&+!w{$dO1S1eO1S1fO1S1gO2S1hQ1L!t<'g!vi'Q!vd&!sH$iO2!t/1j!u|'!vL%g!vL,!vF'k!vF1!sh/!sF$lQ!x^0!s%+!zy,mO1S1n!s2%oO1S1pO2S1q!t{-p!t{3!sH$r!t{3s!t{1p!t{5t!t{1r!t{3ug00;iS1v!z|%!xc$w!ww'1SO2S1xQ1V!wk+<ZS1y!sR-z!ta3{!ut4!|\$|O1S1}O1S1~O2S20!ub-~!ub3!sH$1!t#222!ub1~!ub423!ub0!sh0!sF$4Q!zw$NF!yv%25!zW+NFO2S26Q!zL'Q!zG$!sO+7O2S28!t]19!ss$!~P&ZO1S2:O2S2;Q1x!tO'!s7$<!sx-1S!s;&=O2S2>!sw1?!{@1[O1S2@O1S2AO2S2B!vO,2A!vO2!sH%C!vO3D!vO02A!vO5E!vO1C!vO3FQ12g00=7S2Gg00=WS2HO1g00>CS2IQ!s3'cS2JQ12f1O2S2Kg00?AS2LQ12!sE$?_S2Mg00@CS2N!s;'@nS2Og00AMS2PQ2Pg00AmS2Qg00BMS2RQ!sQ&Q2OQ!sG$Q!sB$C1S2S!sB;US2T!u#%D@S2UQ12Q18O2S2Vg00DcS2Wg00EJS2X!sA$6O2S2YO4g00EmS2ZO7S2[Q!t,9Q!t$$Q2YQ!sk$FMS2\!s7$!t4%!y6$]g00G0S2^Q1oO1O3S2_O4Q!s~%`O7S2ag00GNS2bQ2PO1Q!u[9!tOBVg00H0S2cg00HWS2d!te'!tW%!{,$eO3S2f!tJ+g!syBfQ2WQ!uE&]Q2^Q1f!u5%h!si&O7O8g00I:!sl,QO2S2ig00I\f0f2g00JNS2jg00JhS2kg00KHS2lO2S2mQ11Q!s9%hf0f2O2Q2lO3dg00L!tO$18f1O3O4S2ni214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!{5$4!xi%M3S2o!|+%f0O2S2pQ1Kf0Q1rO2S2qO2S2rQ2o!}K'Ef1!vT&sO2S2tQ1KQ2sQ1iO2!{s04f0p,1Sp,2HSO2S2ui257__arith!t[$5i268__sat417!s8$6i27!s8'8!s8$7i28!s8'9!s8$8i29!s8&20!s8$9i2:!s8'1!s8$:i2;!s8'2!s8$;i2<!s8'3!s8$<i2=!s8'4!s8$=i2>!s8'5!s8$>i2?!s8'6!s8$?i2@!s8'!u&%@i2A!s8'!u&%Ai2B!s8'!u&%Bi2C!s8&3!u&%CO2!vq%g00MNS2vg00NZS2wQ1GO1S2x!#4^$2x!#8/&!#>u'dO1O1S2yO1S2zO2S2{O2O2Q1DQ!#B,%!#6,$|!#5q%!sJ%}!#5a,z!#5a'2{!#5V2~!#5V0z!#5V330!#5V0{!#5V131Q1JQ1QQ1UQ1WQ1]Q1cQ1hQ1jQ1kQ1lQ1qQ1sQ1tQ1uQ1wQ1{Q20Q22Q23Q24Q25Q29Q2;Q2?Q2BQ2DQ2EQ2F!|w$GQ2HO1Q!#6C%Q2KQ!#6/%Q2M!}c9aQ!#3?`Q2cQ!#351!v{$32O3S33!#35&34!soA33Q2WQ!~z0Q2iQ2n!xx$!zp%!zd%3!}M+Q!}%4!tH%5O2S36Q1KQ35!}%6Q2u!so$!z}%!zq%!ze%!zY%!zM%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Ci2D!{''!u'%Di2E!s8'!u7%E!{='Q2vQ2wQ2|O1S37!z0%37!yF$O2g00OlS38!u^$x!s+$!sZ&f0!sQ$f0!sP&i2F1z!v3$FS39f1Q1EQ1yQ1G!#B%$3:!#Gv0!s%G<!s%Ce!#K{&!s$MS3;!s,%<O2S3=g00PHS3>!~&$O6!v0,3=!v$&=!uV$S3?O2Q!u~%37Q!uW-2|!uW&@Q!sz%AQ3>!vl$!su0!#@d%3A!su&BO2!#O:$Q1Cg00QdS3C!yZ&3!yU$D!sU$:!#3[3nO1S3EO1S3FO1S3GO2S3HO2S3Ig00R?S3J!w:%!~;02}Q2~Q30Q31!~G'!~;@1v!uN,K!#3G&|O2S3L!#GU'Q3@!#4B13MQ1v!x`,N!{z'!tr$OQ1VQ3D!sW1P!#3M:p-0!#3PY!#3E9[g00R`S3Q!sE7f3O6S3RO7S3S!#47+g!~[Ci2G4__p!#=8$G!u%'oQ2pf1O2S3TQ2t!~Q/!s+$Gf0Q1K!#H&$rO2S3U!#<i+3S3V!t/$!~s<S3W!s/$!~vZ!s+$D!s+$E!y71!w/1g00SDS3X!vH&!w9'!#7&B!#BH1!#Ue&O3S3Y!#6Q%!vp;Q1Pf!#<^$5i2H6__sat!s6%Hi2I!s6%!sW%IS3ZO4g00SbS3[!{S&3HQ3Z!{YCHQ17Q!|@%\!#<T+3G!#<T'3H!{83]!#<T/3G!#<T4^!#<T/!sh0!sF$_!|yB3KQ3MQ3NQ!{s@!{v[g00TNS3`!|:O3R!xXB!#He1BO2S3aO3S3bQ2c!s<&!#5b$c!#<7'!t;<!}G94O6!#=@A!t:%_!#=@+7S3d!}s,!#J3Cg00U2S3e!ss$Y!zw03F!zr%fO3S3g!t0'!~kB!~c%i2J4__p2!s4$J!x#+g00UUS3hQ2of1!yA$Ef0!vX&i!vJ$O2Q2of2Q1MQ3i!~x$O2O2S3j!#I&$g00UoS3k!{R%O2S3l!#?50!#3b$!s+$Jf0!#F+$VL!#X3%3mQ1xp,1SfCO!#Gg$!#?\w!s+$!#3d%i2K!#?V&!#I;$Ki2L!s8'!tR%LO5O4Q2oQ3DQ3I!#G?/!#>i/mO1S3nO1S3oO1S3pO1S3qO2S3r!~OC!#FK,3\Q3]Q3^Q!}GE!}A$!}M%!#Fc~!#Fcg!v#%sO3S3t!#Fc'u!|IBt!#Fcf!tH%vO2S3wQ1KQ3v!#Fc~!#Fc6!s+$!z,&!s+$K!s+$Li2M!z#'!tF%Mi2N!s8'!tR%N!#F{13rO1S3!#O0%3x!#FQ%!#Cv&xQ39f0!#Cv%3r!#@m%y!#5:%zQ3>!sg$!#Cv/!#Ny%3z!#Cv%{!#Cv%NQ1;!#_c$2AO2Q!#C{+yO2S3|!sZ$y!~A&}Q3J!t>%Q1v!tG,~!sY'rO2S40Q1VQ3|!#:U/41!#D+M!|$0!{tW!#C2[!#BK,3u!#6^H!t:&3TQ3w!#5U4Q!#AuB!s+$!z,&S4!t-%!z00S4!#4\$!z3T!s+$MQ3ZO4Q3[!w|&!#?|$3~Q!wWD!#4Mo!#>n]Q!#<2J!#3K$!#;dQ!#;\1Q!#:|$3vQ!#:lA!#:^+H!#:^~!#:^-!s+$!xJ0!#:L'|Q3}O2g00W_S44g00X@S45g00YHS46g00ZNS47p,1Mg00[bp,1Rg00\f!#>F$]CS48Q12!#ri$!s1$Q1GQ!s:'fb!s:&2|!s:'!#xp$!s3'hold!s3+left!sV&3r!ss'E!#lK,49!t$+ckQ2G!x=$O3!s$5S4:g00]cS4;O3g00^jS4<g00_mS4=O4S4>O3S4?g00a1S4@g00b9S4Ag00cAS4Bg00dIS4CQ!s%~CQ4Cg00dhS4DO1O1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4e!#zk$4fQ3<!u6$DO1g00eGS4gQ18O1O4S4hQ48Q!yV$fOS4iQ2lg00gWS4jQ!sL&Q!sT-k!sT%Q4@Q4eQ14Q16O1!t&'Q4B!s1$!tK$lO1S4mO4S4n!sZ'ig00hIS4oQ4jg00hiS4pQ4m!t-$7O1O2S4q!t;/r!t;-A!t''!s~$sO1S4t!uU&u!uU-!se/v!se'!u'/tQ18!t~3!st$wO1S4xO4S4y!t~+Q!ty$Q4pQ4x!t$$:O1S4zO2S4{!t8/|!t/-BQ!wH%}!#Dt0<!s21!#zJ$4~O1S50O1S5!#[j-52Q4K!tk'!s%%wO1S53O1S54O1S55O1S56O4S57!tI-!tA%@O1S58!sh,!sS%9O1S5:O4S5;!x_+j1S5<g00k9S5=Q4AQ56!vq%5>Q3<!#y[%!#]G%5?O3S5@Q5=Q5:Q18Q1:O3S5AO2S5B!tR,!s`%!wS55C!wS35<!sr$6!sr$4Q1YO1S5DO3S5EQ!s}%F!s}-!sM$!uI,!uD$GO1S5HO4S5IQ2GQ45O1O3S5JO3S5KO3S5LO3S5MO3S5NO3S5OO3S5PO3S5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5Wg00l?S5XQ!#6E$!#J1$BQ1Gp,2Zs!#<?~!#<?;!#@pc!#IRF!#Xs&S5Y!#<?HS5Z!#AH+1M!#st$2S5[!#<;4S5\!#AUO!s+$!#<'kS5]!v]4!#\MU3a!#\5C!#~x$BO2!#\=&S5^!yH&!y<0!#oa3!yH~!yHN!#Z2=`O7S5_!#B}I!#Xm$!#W{,2y!}T%`!#C8P!#c[&f1Q2qO2S5a!#We%1!w'$!#s]2!#cj-!$03'!#cg-5b!w\%!s+$!zA~!zA7c!#3@~!#3@8!xsC!#U^VY!xI$!$%9&!$%6F3b!#_n,!#U@CoQ1Mf0!#]9%FO2S5d!#R'$5dQ3!#U9&!#~s'O!sm%!#H_~!#H_::g00mTS5eQ2Ig00mnS5fQ2^!#:i%g!#;}$hQ5h!uJ$1g00nQS5iQ5hO1S5jg00o3S5k!#9\%g0103S5lQ1Eg0117S5mQ4>Q4fO2S5n!#UC$5oO1S5p!#<N&O4g012;Q5hf0O2S5qO3!$Bx$g012]S5rf0O1Q!sn&!#<y%2S5sO3S5tO2i2O2bs!w@$OO2eQ46!tY&!sV$hO4eQ44Q45Q4?Q4kQ5VQ2jQ!$1n%!$D0%5sQ5sO3!sb3kO4eS5u!se-nQ5Ug013ZS5v!sP'1EQ1G!#Dr&O2S5w!uO'p,2fb!s'&3Cfbg014dS5x!#Kj'1!tO&!s4$f0O!yV%F!|o~!|oZ!|XAg015BS5y!#<i+!|-AS5z!uq+f0!un%1!s>${f0!v&$!{u~!{uB!$=+$fb!#y$%3kQ5Dg015iS5|!zo+1S5}O2S5~O2S60O2g016IS6!x_%Q60g016lS6!#^\&18!uK%2S63Q1K!sL'O2S64!#_%$!s>-!tF-!yk-65O2S66O2S67!t>$7WS68Q63Q64!s+$7g018@S69!s4$3Q2jp-0Q63O2O3g018fS6:!w;$!#q\$2f0i2P1x!wW$P!s9%!}$%9KS6;Q1Kf1f0O2O1i2Q1y!sM$Q!sS%S6<!{?,!|Z%!uU&Q60Q66g019iS6=!t<'!s%/N!tH$!tC'!s19N!sS&!t$$g01:OS6>!tm+;2S6?Q1N!tm&4O2i2R1m!sc$Ri2S1n!s1$SS6@Q17Q17!~L'7O2S6AQ5~Q65Q!tl83k!tlE!sJ$!tl+Q!tg'Q6?Q3k!tb,!t]%!tX'BQ5DQ5D!sZ&5DO2S6CQ5}!xN'g01;VS6Dg01<;S6E!ta,5|Q5|!tY:6E!sw'|f0O1!tC&PS6F!#L#'!#R7&!uy&!yd,GO<S6HOBOBS6IO<O6!#3y~5Q29!#y,%!{,%J!#y,+65!#y,'66!#y,16K!#y,/65!#y,36L!#y,/!sh0!sF$M!#n4k!#?I85Y!#?LDW!#x0&!#SN&2@O1O1S6NO1S6OO2!#Ku&6PO7!#oBB!t?J!#F0&5gO!$6t&O7S6Q!#nbG!#4b%f0O2S6R!$3d$6OO2S6S!#4\$5[!~~$!#4Y%!{6%TO2O2S6U!#FD-!#7s%p,3HfbO!t7%!#7y~!#7y9!s+$Ni2T!#n|&!tF%TO4O3O6O8Q5eQ!#@o,Q5jQ!#@]'Q5lQ1E!#?c&eO2S6V!|W/WO1S6X!#@X+Q!#@L+Q!#@G0mO2O3!}[&!#@65n!#@60rQ5Tf<!$]:+!sk&qO2Q5sO3O1!sf3r!sf1vQ5SQ!#UQ32|!#UQ$5]Q5^Q!#I@~!#I@~!#I@7!$?D+6!|1B!$?D$!#IC\2:O2S6ZO2S6[Q1KQ6Z!#IF~!#IFU!{6MuO2S6\!#Hc$6]O1S6^!{135t!zr=v!#H&3RQ!#GU/yQ5QQ5!$@?$|!{,$!th@f1!#e[+!|Y7!#l3%!|U/!s-$FQ!#H\+2!#C+'!sT&!s,+2Cw!tZ%!$fl'!#HL'!s6$!#HN~!#HNC5zQ!#F{$!uX%!#F}~!#F}D!v=%60O2Q61!s5,Q!#FO/!tw%2S6_Q1K!sZ/S6`!#FS%!s@06O2S6aO2Q68Q6_Q6`!s+$aQ69!s/$_!#F0&_O2O3Q!#F'2!#A5&KQ6<!xG1!#EX&!t^&!#EZ$Q!#@d~!#@d,6JQ6KQ6LQ!#?P~!#?PS!#=$$!#57&S6c!#?>,!#>BK!#>8&!ss%dO2Q!#=s4!|h'Hw!#=t~!#=tF!s+$!#=h+1EQ2|!$`$$6eg01<ZS6f!$Ms$6gO6!#5xLtO2S6h!sp&iO1S6j!#>'Fx!#>'@y!#670|Q5Pf;!#>'3{!#>';|!sf057Q5O!#5Y,1E!#{\$52O2S6kQ4KQ3rQ3rp,4C416!#77%3r!#5W'Q3r!#V{~!#V{~3tQ5yQ!$6t'!{@E!$xA%Ef0!$6:$6lQ6l!#W#&!#=R~!#=RFQ1`!w^$!#UY,5|Q4KO1S6mO2S6nO2S6oO2Q61Q3rQ6o!#7:%40Q1!xT$6oO2S6pO!s<1!sw0!~-$!uq$rO2S6s!#79$40Q6p!s+$sQ69Q40Q40!#79%40!#79C!yw%!#Pv%3rO2!ti$rQ!#U\^!#To'6AQ6nQ6q!#Td_!#T3'6CQ6m!s/$DQ!#SqKFQ4K!sc%O<!#S<$t!#9V~!#9V'!|:6!#SN$!x-$u!#SN,q!#SN+!$wh26v!#SN0q!#SN4w!#SN0!$wh26!#CI$!$BJu!$A\I!#q8-@O1S6yO3S6z!$ArU!$A]'2C!$A]~!$A]K!s+$!#:c8!#:CK}O2S6{Q52O2O1S6|Q4K!#:;=56O2S6}!#:>=57!#9V0;Q5N!#9V68O2S6~Q4KQ49Q49p,3C5!#9U&49!|f$!tM$49!#iR~!#iR~!$Sk2\O2S70O3S71Q5yQ71!#9nV!sl%2Q72!#9n-2NF!#9o~!#9oD49Q!#9Q&!s1$!#Ie-Q49O2S73Q1K!sN'S7!#i2%!s<,rO2S75!#9F$73Q74!s+$5Q69!s/$!#hc&73!#9FD!yg$!#9F%!tJ%6!#9I&!#6x~!#6x>6uQ6vQ6wQ!#5d|!$-\E!z1+S7!#zSA71Q2WQ!#5{W!$Po,!zk%8O2S79Q1KQ78!#685!z~&p,3HNFO2S7!zc%!#6G~!#6Gp6{!#4|$7;O1S7<!#6?A:O2S7=!#6?>;!#6?0BQ5M!#5n/3h!$+-$Q3yQ5?O2S7>!$r$$!s;$49Q1!t2$?Q3z!w2%!#69~!#69<!$JB$!s%/Q!#BY-48Q2Hg01=;S7@g01=gS7A!#q]$>PS7B!sJ$MO2S7CQ!s?$Q!s:&KO2S7D!s4'DO2S7EO3O3g01?9S7!yY$G!t,%Q!s/c@!tI1LO2!s7'!tO+!#O6%2S7HO3O3Q!tO%I!sh:JO2S7J!s:1IO!s1+GO2!sk-K!sk'I!s/4!sA>I!#3d&!$JB6!s$/!#4+&g01?eS7LQ12Q!%5>$2O2S7Mf1Q!s;/4O2f3!$8@&O4O4!#4aCM!#4VZ!#<$%!%4u$mO2S7NQ3sO3S7O!#;z'!#5c&!t3\!$o6,!sr&5YO8O8!t%D!$i|O6!$i|B!#Yr$3f!#gx,!tNA!$lxQ!te97!teD!wI/!%C_%2S7P!%&x&AO2S7QO3S7R!vk$!$m=D!t=A!#u<0!s%K<!s%R!se16N!$JO,7SO1!s$aS7TO2Q2cQ7P!yp'!wD:8O6!xX_!#=O?!wU$!w~&<!w~+U!{R+!xcE7U!wU93p!ub/VO2S7WO3S7X!uj0!uM~Q7N!u=ONQ3aO3S7Y!tnR!#B>ZW!xgE9O6!v>z!u[%!xUI!wx&!vk'O7S7Z!v3~N!v3B:!v3G!tN^U!tNB;!tN0!wDW!#OP15?O2O3S7[!#:j+7PQ!#Oa$\!{$O\!}?':O2S7]O3S7^!#;f,YQ3cO3S7!$|0,8!s$3!#I+@i2U4__x!#DR$Ui2V4__x!sB%Vi2W4__x!$Jd$W!s+$!$f|%i2X4__p!sN%Xi2Y4__p!sN%Yi2Z4__p5!s4$Zi2[4__p6!s4$[!#D@A!#JW'3Q3q!%A]$!%3n%f2!#]+0Q2of5!$+u$3H!$rE$hQ2of7!$LG%3!$qP%!$}'&Q1MQ7Tf3O2f8!sU'!sP%4!sP$f5!#Ge&f5Q7VO2f4!sM15!sM%7!sM+7!$QV$5!t/+KQ18f6O2f<!s^/9!sM%8!s^+8!t,%9!s^1!xM$`f?!#Rr%`fA!sk15?O2Q1Ef:!#Mh%a!#Id'7a!y3$!sM%!uf%!vI1!s+P!$Oc&U!s+$V!s+$W!$Ou$!s+$J!s+$X!s+$Y!s+$Z!s+$[!%5#%2FAQ21O2S7bQ3U!s9%NF!%5;$7cQ!#[E&!$v8&1rO2Q26Q3|!$Pm%FA!sD%3yfCfDfEp,3DNF!s+$S!#P-$p,2D!$Q?$p,3HFAO!#O9$!#XD~!#XD;!#N&$8O2S7dQ6fQ49O1S7eO6!#N`+!#OZ%>O2S7f!#Nk%g!w~$=!s`&h!x9,=!~F&i!s4$f!$&8$7jO2!#P14B!#P10CQ5L!$1#43r!$1#~!$1#~!$1#D!%%`'7k!sVA!$u;%!$1#V6lO2S7lQ1KQ6l!$0u~!$0uu7jO1S7m!$0_M5C!$0_3K!$0_/5FQ5J!#W/9r!#rx$7n!#W/&7?!s>&!{L%o!#W/,!#y8-!sh%7nQ49!s^'f0!#W[~!#W[B!#:%%!zs3!#Rf$7Mf!$cy'O4S7p!$gbC!#I7\Y!#>fG!$aZ$!#FZ6!#@U\3tQ6bO3S7q!t&$!#@?H!#?~$!}M+!$bzI!#@k$!#;1,1!#<V$!y[&3if1!#<v/Q3v!z#&rQ1Ef!#jr&s!#6B+s!#;U$3v!#bD2!#:v$!#bJ'1S!#9L$O!%+Z$!#96~!#96:7oQ6f!%3}$7tO6Q7dQ!#9306}!uc&uQ!#8u&!#8j$6}!|e&v!#8j6F!#8j0!$r6'!}/0!$;RF!#cM7p,2ck!$;K?3rQ4K!sM$!s'&3Cck!$;C&2c!$Qz$!$\g%ck!$;?~!$;?L2ck!$[<~!$[<Fck!#pP&!s3'!$;902ckO2S7w!#B4$!sT&S7x!#Db%!s>-rO2S7y!#pX%wQ7x!s+$yQ69!s/$w!#pX&w!$;3E!x4'!$Ya'ck!$&~+!#p[~!#p[~!$;,`!#o{'S7zO7S7{!#6r'7{!$:}Q2CO2S7|!$R70!s;%}!#p35!|[$HckO!$;6~!$;6T7oQ7t!$:vD7vO1S7~!#p,AH!$:[?5IO4eg01@CS80!#58$O2O6!s$?g01@dS81!$:a-!%%I$hQ5WO3O4S82eQ82g01Ak!#A4&!%&=$I!s/'!%%}'!%&X'!%&j&!%'?'!%+B&Q!%+}+!%-Q'y!se3!%/~+!%0n'n!sJ4h!#7`&!#l5@S83f0O4Q!uY08!uN$4eQ84Q3C!wU$fQ6yO1S85g01C9S86!%:4$1D:S87Q2^!%M|$8!%+x$<!&-m$8!s'$:g01D]S8;O3O2S8<Q5l!&-j$1O3!x[&85Q!sw%Q87Q!sj+3!&+1$8=Q!sb'>Q5lQ3<O1O3S8?!sc;F!sV+@Q5l!%eo$3S8A!t;@4~!t;%B!sc$S8CO2S8DQ5l!%e`$3S8E!sf=3oO1S8!tF%S8GO2S8H!u]$4hold!se%I!tM>|O1S8J!u,+K!sb%left!sb%LQ1SO2S8MO2S8NO2S8OO2S8PO2p,2H9Q3CQ8?Q8Pp,3H25!s5$AQ8O!s5$!sD%EQ8Np,3H13!s5$IQ8M!sD$6!s5$LQ1Sp,3H30Q8;O4!s$,!u&-<Q5lQ6{!w|2!wX$!$u6'3<O1S8QO2!sL2!wN$6V!s<2!v|$6h!s<2H!sx-BQ53O1S8R!sx4K!sL14O1S8S!sL&1S!#Wo$!s$%S8TeQ8Teg01E9Q4>!wA$48g01FAS8U!#y&$FaS8VO2S8Wg01GiS8XQ12Q8VQ8:Q4}O4Q48Q8WQ!s=,=Q8Q!s=51FQ4e!sT6BQ4t!s=6FQ8R!s=6JQ8SO4Q2GQ8W!}u1S8YO3S8ZeQ8ZQ3C!v-$^Q7b!#8Q$2oQ3OQ1KQ1G!%lc/5!{?$[O1S8\O2S8]O2S8^O2S8_!s]&!$r:-!yp$`O2S8a!s{'LQ1KQ2|Q!s`%bO2S8c!s`'!$S/-5DO2S8dO2S8e!sF&!#?e%!{n%2S8f!sU%hold!#:I$8gO2S8h!sU2!{a$2S8i!sU%left!sU&jO2S8k!sU&!$DT'!th%lO2S8m!sB&!$2:'!sB%nO2S8o!sB'!#@~+!s|%pO2S8q!|t&rO2S8sO2S8!tR$uO2S8vO2S8wO2S8xO2S8y!%T$%^Q7b!#EP~!#EP:ZQ5\f0Q7b!#^5%3HFAO3S8zpB!#E\~!#E\=!u{G!u]0!v/@!$+OH!#CEo!%i'CY!$CU21}!}T$!#CU%8{O7S8|!#CU'8{!%5wT!#C]$1!#4e$}!#CW%1O!%5v?2FAO2!xu2~!t5$!#\I~!#\I:4Q3CQ8_Q8yQ3CQ3OQ8^!|-~!%tzl!uA5!u,'HQ17Q8\O2S9!&B4,8\!$K{'8]!#jR0S91!$K{/8\!$K{392!$K{/!sh0!sF$3!$6%~!$6%5!|XY!%?2J!&;J48[O1O3S94!#[8&!|9O5aQ!&9=$!vV2!%`R&!%>`~!%>`@!s+$!#LO'!{q$aQ8xQ3CQ63Q8`!$;M~!$;M;Q!#RCq3RO!$4c0!x%GS95!#5?'Q6Rf1O2Q!%K'796f0Q8`!$|l-!#_K~!#_K@!wu~!wu~!wu-3RQ!%&y/6P!#:3T6SO2!#:%$6O!#:%963!wv~!wvM!}%&cQ8wQ3CQ3LQ8b!x2~!x2s!%o4-4!%o4S6!#5`5!%o4O9!sA%!|Ls90Q91Q92Q!#:s~!#:s~!#:s9!%&j$!#:`^35!#:`~!#:`keQ8vQ3CQ6_Q8d!#L[~!#L[995Q!#8c$d!$w\/!#8d~!#8d~!#8d~!#8dM!$|G/c!#8dUd!#8d&5D!#8d:_!ww~!wwN!{-&hQ8u!s/$fQ8g!{-~!{-Dg!#XO%p,2Hh!{-~!{-~!{-~!{-Q7z!{--7z!#EcJ8!{1/7|O2Q7}!#Ec69f0Q8f!wv~!wvN!{,&kQ8t!s/$iQ8j!{,~!{,Dj!#`#%p,2Hl!{,~!{,~!{,YQ98Q!y0%i!uy~!uyN!y0&mQ8sQ3CQ40Q8l!v5`!&42b!#D#~!#D#~!#D#Ht!#D#cv!#D#~!#D#koQ8rQ3CQ73Q8n!#M^~!#M^|77!#M^R79!#@Z77c!$s,-3S9!wK%!#MpI!#5Ix!|o~!|o~!|oE!$xL$!|o_78!|o:!#jU,NFO2!xB2!wg%!}3~!}3NqQ1S!}3$wQ8p!#=}~!#=}Bp!$2Y-!#=|~!#=|~!#=|^7w!ux~!uxMO4!$&z1!$'&-!#|%&g01HIS9=Q4>Q4cO2S9>!#nf$9>!#s^%!sT/Q!sO&dO2S9?!sO&?!|I$!sO9lO2S9@!sO&@Q6O!sO;sO2S9!&n0%9A!sx>wO2S9B!sO&BQ5D!sO:53O2S9C!sO&C!%'O%!sO74O2S9D!sO&D!sO>5O2S9E!sO&E!tr=59O2S9F!sO&F!sO>GO2S9!&fK%9G!tI'!$,e0!s$'S9HeQ9Heg01I!$8e&8U!%Bu$O2S9IQ8X!%C'%4cQ21!$+V$!s=0dQ8]!s=6lQ6OO4S9J!s@4s!sW9wQ5DO4S9K!s@353Q2C!sW554!s=95!t,859!s=9!v>$4Q2GQ9IO1S9L!$9T79MO2S9NeQ9NQ8;Q1SeQ1Seg01JVQ4>Q9LO2S9OeQ9OQ3Cg01K_S9P!$:$-Xg01LgS9QQ2kQ5=Q!&G1$5?O3S9RQ4oO4S9SO4S9TQ2oQ!sb2Q!s],!&Fi+17O3S9U!sb&VO4S9W!sbAu!tA,X!s]&YO4S9Z!s]AtQ!&AO%6!#v'$[!sb&\O4S9]!sbA}Q58!$zo3<Q50!$y%/9^O3S9_!s~&`O4S9a!s~>A!sO&bO4S9c!sO>@!sO&dO4S9e!sO>E!sO&fO4S9g!uI@!&EJ%!v,,hQ2lO4S9iO4S9j!sbD!x+0k!sb&!s'$m!sbD7Q1IO3S9n!s]&!u&$p!s]DI!&GI$9q!s]&rO4S9s!$3+$9tO2S9uO2S9vO2S9wO2S9xO2S9yO2S9zO2S9{O2S9|O2S9}!&`8/=!$Vp'3:!$kd$2CO2!#;i5!#DP-!#;u4!#;W/!#<%?!#Zz~!#Zz9!#NA@cQ2cQ!$t$'!#z10!$w;C!s`-!#[vJ~!#[v'Q1MQ3<!%Y<%<O2S:0O2f1O!$sG,1!$oq%!#\?5:1f0Q3?Q3:fR!#?1~!#?1@!s+$!#EE%!yL~!yL~!yL;!$7'B7_Q2WQ!&EY+!yLJ!$|:$!%D~+!yLI:2!#bD-1KQ:!'3q&!}t%f1!}s,!yB73f0!z+&!~P$!yJ~!yJR!$IN%!{V$5o!#4;'5n!uF,O2eg01MmS:4Q4>Q9RO2eQ2kp-0g01O2S:5!#6%%9SO3g01OOS:!$Sq,g01PSS:7!sK-S:8O4Q!su%:8O2n010!s#$20101eQ9TeQ3CQ9WQ9}!#6&+5w!tm+1GQ17!#6&0!#SHL!{\~!{\N!&T|Q!%'-$f!%5f,!%6N$:9O3S::!#SfV!&U<&Q1EQ2s!sz,!#]d7!&UD~!&UD@!s+$!#580!xZ~!xZx!$;cK!xT+]O3!#4UU!#Y/,M!xD'7!#4D;!#c$~!#c$P!#40'6W!~A+6V!u2,O2e!#34%9U!#4''Q!#3~+VO3Q!#3y-Q!#3t+VO3S:;!#3t+;!#3t5W!#3t$ZQ9|!#Bx,A!#Bx+@!#Bx~!#Bx+!z:$!zF%!#Wo;~Q!#?^$BQ3@fQ!#?^~!#?^~!#?^L!v2F:2Q!#<N-AO2!v:~!v:S!{D0]!{D,\!#<N/!{D'X!{D7Y!{D=YO3S:<!{D,<!{D6Z!{D%]Q9{!&43/!$mT%!#3/$|!#8M+!$XU$:=O!%%q'CQ3LQ:=!#6{}!$9fr!wH/!#9&~!#9&~!#9&O33Q!#>H$>!#9,e35!x|2!#92~!#92b6eQ6g!'5D'18Q6i!|t,h!u?2!|y-[!|y7\!|y=\O3S:?!|y,?!|y6]!|y%aQ9z!#9?+6~!t^'!%?}$9^!#F7~!#F7~!#F7]!%KW'8O2O3S:@!#F/af1!sq%!zY7!$d$~!$d$@!s+$!#3}~!#3}~!#3}$!$c<,!#F%F!xF'9^O2!#F1^8}!|1%f1!|-,!xI7!$cT~!$cT?!s+$!#=j57;!#3t+{!u2,!#3o,_!#3o6`!#3o<`O3S:A!#3o+A!#3o5a!#3o$cQ9y!%A>/!#=j'7?!#=]%B!#=]-73Q:B!#=]~!w;~S:C!#=`~!#=`~!#=`O71Q7!#Od2S:D!#=`X78!%?l$!xz%E!|`6!$%_~!$%_O!%?[&!|h,hO2S:F!{4$i!u8&G!|f,5A!|f7b!|f=bO3S:H!|f,H!|f6c!|f%eQ9x!#Op,z!~A%7>!#Oh~!zDJ!#Oh+{Q3yfM!#hH~!#hH~!#hHn!#Oh2zO2!v:~!v:S!#8|/j!ya&g!#8t15@!{47d!{4=dO3S:I!{4,I!{46e!{4%gQ9w!%HA/!#8t+n!|f&J!#8t-40Q:J!#6j}!'RI6!w3k!#8q~!#8q~!#8qI!%Rh$!#OE^7r!#O8~!#O8g!%CL&!|D,v!|D&u!|D3E!|D7f!|D=fO3S:K!|D,K!|D6g!|D%jQ9v!#B:2!#Y%-49!#kL-L!|W&MO2!u-,!sF-NQ!+6Y%1Q0S:O!tk'5lf0O1g01R0S:Pg01RPS:Q!$$o+8O2O1S:RO4Q2lO3O!%\~,CQ!%4G$!tA'!t1'Q!t+/!%g0$:S!%_d,2lO3S:T!#Q5~!#Q5F!|6Y!&>zD7!%t~H1!#X}%U!#BF1V!&>^N79!#BE,!xZ,W!xz&X!|u1Q!&>M~!&>MLQ3CQ:NQ:T!wE4!'G%ScQ:9!vX&!vQ;Q:Nf!'Fy%g01RmS:Y!}O+9!''#'!#IQ~!#IQ~!#IQ-:V!#74R:X!#H^~!#H^_Q62g01T<S:Z!'Tm+!&>^&!{[$!#4P&!{],[Q6:!$=g%:ZQ5|Q1Mg01TV!'0U36G!s96O<!zNa:9!zNJ[!zN'S:\O4S:]Q85!#7Y%49g01U8S:^Q6yf0O2S:_O2Q1KQ:_!#8A%5}O2S:`O2O2p,2WNf1g01UbS:a!sj+Q!se%!v2$bO2S:c!sh$bQ:`O2S:d!#7U%!s<+LO2O2S:eQ68Q:cQ:d!sB,!#9]%!%^J,!w5&1S:fO2S:gO2Q6;Q:cO1!&PW@:bQ:!'9\%Q!td%hQ:`Q:g!&bz9E!&bzE!&al&!'7j41E!'7j9:i!&R1%76Q5}Q:fQ6HOBO<O6f0O4Q:e!#:3~!#:3H!~f6!%pmD!$:WV71!%p@/S:j!sVBPQ2WQ:!&2b&!$4^-!tL9!swI!#`W11!$DV&89O1S:kO1S:lO1S:!'1/$!tJ'S:n!#5EG!%pf&!|'%7!$;d%K!+?W$7!$-G/oO!&,`&MQ78f2!sO%2!#aK$!tM$!|6$p!#633Uf0!}&&H!$Ze%fFO3S:q!~F%!s+$!#6H~!#6H?i2\3Hx!#3y$\O2i2]2H!'D]$]!|V%O8O4!#XM02oQ!#XE$!&&i%!vA,!#I2$!#Cv>7hO1S:sQ!#Da/e!#G509hO4!#G\4i!#G\<iO3S:t!#G\+t!#G\5j!#G\$mQ9u!#Er%!#G&$:L!#dN'49!'Dm$:u!u=-!#9B-!sC$v!uM7:LO1S:w!#FE3x!#FE~!#FE~!#FEB!#BZF!~h'S:y!#FrI2]O3S:z!#PR0!&^OS:WO2S:{!#Fz,!x#$|!xD&!#Fr~!#Fr^vQ:x!#?Jf2]!#?JCv!#?J&Q!#Fm+:L!#A+'!#xF~!#xF~!#xF':y!#w^R:{!#Fj6!y3~!y3O!#ml~!#ml~!#mlM:U!#RO%}!$+Ne:W!$+ND!#L6~!#L6M!#IU-:LQ!#IF0:L!#IF%~!#IF,Q!#IA':L!#GQ$;0!#Hy&~O2S;!uk$oQ!s<+!so%!v/+O2O2S;2Q68Q;0Q;1!sO3:fO2S;3!#I/$;0!#I/H:hQ:~Q;3!#H|_:i!tN$L!#I}&LO2!#HS6;2!#HS~!#HS~!#HSU!#[G$!&X<+!#HPF}!#HP4!#G4W:o!#G4/:o!#Cq,;!&Nu$!#Fl6Q!#FW~!#FWL!s+$\!#OF%!#FJ0!$ou-:r!#D-'7=!#>h$;5!#FE-!#Cv8rO1S;6Q:PQ:Q!%t+&!|m%1!#FW=k!#FW6l!#FW<lO3S;7!#FW';7!#FW5m!#FW$pQ9t!#FW0u!#FW/IO2S;8!#FW1!,1v%;9!uZ8uO1S;:!#FR2;;!#FR~!#FR~!#FRf!#e`';<!#FRJ!|c%!w-$=O3S;>!#F]b|O2S;?!#F],!t&$@!#F]~!#F]d;9Q;;!#fQa]Q2cQ;=!#F]B;9!#F]6u!#F]~!#F]~!#F]4;<!#F]R;?!#F]~!#F]~!#F]~!#F]~!#F]1z!#F]$;A!#F]f|!#F]~!#F]|u!#F]2u!#F]$;B!#F]8u!#F]%C!#Ev%;BO2S;D!#F]%C!#F4,u!#F]2EQ68Q;CQ;D!sO3!#F]$F!#F]%C!#F]K;BQ;F!#F]cuQ:u!#F]&u!#F]9E!#F]~!#F]~!#F]Vz!#F]S;A!#F]i!#f_%7O2S;G!#Fh/;!+1^-;H!#Fh~!#Fh~!#Fh1;5!#Fh/IO2S;I!#D?,!#D48;5O1S;J!#Fh&I!vO$!#Fc?n!#Fc6o!#Fc<oO3S;!$-r+;!$-r6p!#Fc$s!%DW%!uJ,8O2Q:B!#FP+I!&lH$;L!uB88O1S;M!#FP3N!#FP~!#FP~!#FPe;>!#FP'OQ:D!#EeT;@O2S;PQ:E!#ER~!#ER`LQ;N!#ER`;=Q2cQ7!#e1C;L!#ER5;8!#ER~!#ER~!#ER5O!#ERSP!#ER~!#ER~!#ER~!#ER~!#ER0;>!#ER%Q!#ERe;@!#ER~!#ER{;8!#ER1;8!#ER%R!#ER7;8!#ER%S!#ER&RO2S;T!#;p%S!#E%+;8!#ER2UQ68Q;SQ;T!sO3!#ER$V!#ER%S!#ERLRQ;V!#ERb;8Q;8!#ER%;8!#ER9U!#ER~!#ER~!#ERU!#Z#$!#ERPQ!#ERpIO2S;W!#ER0!#nz,S;X!#ER~!#ER~!#ER2IO2Q:G!|M&!#B{8IO1S;Y!#E?&:!v<$!#E??q!#E?6r!#E?<rO3S;Z!#E?+Z!#E?5se!%\h9O4O4g01VI!t%-!%Wm$!t+$O2S;[Q9SQ48Q;[Q9V!s/'Y!s/'\!s/'`!s/'b!s/'d!s/'f!s/'i!s/'l!s/'o!s/'rQ2GQ;[O!&hz;S;\O4S;]eQ;]Q44Q8U!s%$VQ12O2S;^Q6EO2S;_Q;_Q8UQ!s7$p-0f0!sM+p-0f1g01WRS;`p,3RNGQ8XQ85Q6EQ!'nQ,f1!'#$$O1f!+My%^1si2_1kn200112Q00012112^12_i2`1a!s?&`!s?'Q12S!yL$`S;aQ8X!t]%!t<$VQ12!%Wi$O4!#I%+S;!vU%_!sS7!%W_'!sX1c!sX=u!t,4d!sS=tQ18!sS1e!sS=}Q52O4Q4KO4S;f!sN@8!sN+g!sN<5:!tK4h!sS@!v#7i!sX@7!sS1j!sS@I!sS1k!sS=>!w%4l!sS=6!u\&!v+$m!{Q$_O1S;nO3S;oO3S;pO3S;qO3S;!~-$sO3S;tO3S;uO3S;vO3S;wO3S;xO3S;yg01XWS;z!{+&1EQ1z!%R&$;{!vB$AO1S;|Q3=!#Hq'5}p,4FpSs!+S>&}O2S;}Q:\g01YbS;~p!,sz'<0!,~^,OQ18O3S<1O1S<!'&X'1SQ1EQ!,D;$1zO2!,q4&!sf%3O!'r|$000S<4g01ZCS<5!sG-6Q1P!#6F+<3!#@S$<3!sE$!#B]&S<7g01ZjS<8!sa-9Q1K!td&2S<:!sl$!s7$!sl%M!sl$!%#K,S<;g01[QS<<!sl-=Q<1!uX'z!uX$!sT'>g01\7S<?!sT-@!sT,<3p,1S!sU,A!sf$2!tD$2Q;~!,Vz'<BQ!vM'!s:$!vL'3:!vL$!sN,C!vK/DQ<5!sA,E!vE1!%j[%<C!vE2FQ<8!s[,GQ!v40C!v4&C!v42HQ<<!s[,I!uX,3:!v-0JQ<?!sN,K!v$-CQ1G!sN,L!s_$!s=%!v#$!,>k&<M!v#,3r!v#-y!v#%!sN+N!v#/OQ<5!sA,P!v#1N!v#&N!v#2QQ<8!s[,R!v#1N!v#&N!v#2SQ<<!s[,T!v#-y!v#0UQ<?!sN,V!v#-NQ3r!sN,W!s_$!s=$!v#%!,]]&<X!v#,2|!v#-@!v#%!sN+Y!v#/ZQ<5!sA,[!v#1Y!v#&Y!v#2\Q<8!s[,]!v#1Y!v#&Y!v#2^Q<<!s[,_!v#-@!v#0`Q<?!sN,a!v#-YQ2|!sN,b!s_$!s=$!v#$!,8b,<c!#3h,\!#3h%dO1S<e!#3h&!sR$!vA%\Q1y!sc/fO2Q27!vC/gQ<5!sH/h!ub$!-/$%<iQ2oQ28Q1KQ27!s:$!uk,jQ<8!s`/k!s`$\!#3e%l!vU'\!t?$Q1M!sh$!vU0mQ<<!sh/nQ<d!v/'f!vW0oQ<?!sP/p!sP,27!&$_$!sR+q!sc$2!t=$!v[%!,qc&<r!vZ,2!}b%S<sO!wK&!#7A,2:Q!-+x%!s^%tO2Q2=!vU/uQ!#7<%!sG%v!vT&!s4%w!vT$>!vT$=!s:$!uj,xQ!#7:%!sQ%y!sK$!tZ$!#J&$!s4$2!%i\%2=!vP2zQ!#72%!sd%{Q<s!vO't!vO0|Q!#7,%!sO%}!sO,2=!#7,0~!sa$2!t:$!z&&!-4T&=0Q!yl-FA!yl2!sM+1O2Q1a!v=-=2!yl%!sH+3Q!ya%1b!vG$a!ya1=4!ya%!sU+5Q!yV/1!'Y'&a!v+1=6!yV%!s]+7!y+,=1!v,/=8!yV%!sP+9!sP,1a!&rf$!sR+:!sc$2!t=$2!&_}$Q!&}f$!&hV$!#Np&f]!#>w$=;Q1EfV!s3&<!tz&EQ=<Q5}O2!s1$;Q;|O!#Uf$==f0!sp%p,2HwQ!&~,$!&Uw$!t%+b!st&>Q1Ef[!s3&?!t%,?!t%,>!t%-@f0!sp%p,2HhQ!&~Y$!&Nr$!t%+g!st&AQ1Ef`!s3&B!t%,B!t%,A!t%-Cf0!sp%p,2HlQ!'#,$!&Gn$!t%+l!st&DQ1Efe!s3&E!t%,E!t%,D!t%-Ff0!sp%!&,=$Q8qQ!'#N$8p!t&,q!su&GQ1Efj!s3&H!t&,H!t&,G!t&-If0!sp%fNQ2jg01\]S=Jg01]CS=!#5?'O2Q<ieS=LO1S=M!tC'8f!-@1$fI!sK&S=NfVQ2jQ=JQ=!~N+O2Q<weO1S=O!s`,Q!s`%Q!sH&S=Pf^Q!t-%Q!sL,!#9{$fY!t-+Rff!t-0!#::$Q1PeS=SO1S=T!sc,!{|$Kfa!sK&S=UfnQ!sL%V!sL,i!sL%i!sL+Wfv!sL&X!sL,!+D5$fq!sL+Yf~!sL&Z!sL,y!sL%y!sL+[!#[S/!#[k-!#[_-!#[YF!#[;4!s%D!+,]&]dS=\Q!+,X&^PS=]!s1%_9!s-&Z!#Y6&=^!+'5&QO2O3S=_!+'V0NO2S=`!s:'CQ!sp$Q!s\,EO2S=aO3S=b!#Sb$!++T'g01`8S=c!s1&aQ1!+YF%=dQ7EO3S=e!t91RO2S=f!t9,!s/%!t?,DO3!sW1FO2S=gQ!t1$Q=dQ!+-3$S=h!#U>&Q7F!w\%i!v9%Q!v4'Q!u],D!s/'JQ!u9'S=j!sP-f!tC1PO2S=k!tk3=`O3S=lQ=g!u|2Q7H!s/'EQ=a!td-O2S=m!tf'!s/+i!s/4!sJ~!#a}&O3S=nO3!s$?!#bH+L!uC$!s+-!+/x$8O2f4!s80=O2f=!+02-f!s^7;!sL1f6!s>&9O2!sZ$!+1-05O2f3!sl6<!sl27!s>&:!sl%O4S=o!#dPC!s=8g01aJS=p!#dlT70Q5yQ2V!#d?&6S=q!%1ZIU!s`$!%Z5$e!sr&!+%=$3o!%M<$!s3$19O2S=r!$k[+8S=s!t1,!u]OQ!uXW32!uX2!uUJN!uU33!+0l'<!$n4$=t!u]-4~O2S=u!u]0v!u][!wIJ!t]&=O2S=w!wT<:k!wT/YO2S=x!tu0y!tuD!$#}[!tC&dO2S=z!#khG=zQ2W!+89+O7S={!yD~!yD4Y!{v4!%V$O7NQ2eO3!yR4YQ7PO3Q=zO3S=}!#wb,!w@~12Q1>O2S=~!w@I~!w@2!w=[|!|p\YQ2YO3Q=~!z^-!tTC!'k>\=wQ7QO3S>0Q!+1AR=w!vDL!tnW!t`&!+6;H!+3P$!t`N!xtAx!{g0!srC!+46E!t<@u!t<P!srAr!sr:!%%'V_Q!+2h-3cO3S>1!wUH!s[%>!%<h$!sl-_!$UY%;|!%$0/!+2]2S>2!+2jJ!#z/$!s+$V!s+$Wi2a4__x!+2&$ai2b4__x!+2&$bi2c4__x7!s4$ci2d4__x8!s4$di2e4__x9!s4$ei2f5__x1!$#_$fi2g!s5$!-;y$gi2h!s5$!#xz$hi2i!s5$!tb%iQ1!#I|H<dg01anS>!#Tn&>4!#U/$f3!#WU'f=O2S>5f4!#WI,>6Q<sQ!s\'!sY&6!#[F'f=!+2S$!sV,7Q!t$+9Q1EQ>5f:!sF/8!#M>+<!#M>$<!#M>&>9Q<1!t:+S>:!#Vy&Ef9Q1F!#Qm$3kQ1Of6O2f>O2S>;!t$'!s},!-Ek$f=!#O|&!sn'f;!sf,7O2f?!te,!'wF+=!'wF$!'}C%!tH$7VO2f=!sq$!sM+>!sM%!#Wl'f<!+4v$>!#Q>$!t=$!#cZ$S><!s]/!sL$!s]/!t+$!s]%><!s`&?!s`$!#U'+=!#Tv$>=!sj%!s3%>!sk'Q>>!$2{,1EQ>=!#U0'!uU%!s+MS>?!sMD!$&&'!s+$!+5Z-a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$if0f`fgfnp+01Cp+01Jfm!%0x$fp,1Sf_!'PC$+01Dp+01Kfeflfsf@p+01If?p+01P!+5Y04HNFa!+5Z%3HSap,4HFAaOJS>!$'7$!$+#wi2j2H!$?g$ji2k2H!t4%ki2l3H1!#3Q$li2m3H!-[`%mi2n3H!#3e%ni2o3H!-Q;%oi2p3H!-19%pi2q3H4!#3-$qi2r3H4!#3I$r!%;P$n20!$&i$1012!s/$0!tU%`i2s3H4!#4+$si2t3H4!#4G$t!s`Eu3H4!#5&$ui2v3H4!#5Q$v!s`Ew3H4!#4H$wi2x3H4!#4d$x!s`Ey3H4!#5H$yi2z3H4!#5d$z!s`E{2r!w5%{i2|2q!s2%|i2}3H3!xD%}i2~3H3!xW%~i303H!,E<$!-]T%pi313H!-5_$31i322r4!s2$2i332q!s2%3i343H!-=,$34i353H!-=L$35i363H!-V1$!x#&oi373H!yq%37i382r!sR%8i392q!s2%9i3:3H!zD%3:i3;3H2!t,%;i3<3H2!sM%!zF%ni3=3H!#:5$3=i3>2r!t?%>i3?2q!s2%?i3@3H!-a~$3@i3A3H!-bE$3Ai3B3H!-bd$3!zt%mi3C3H1!u#$3Ci3D2r!t+%Di3E2q!s2%Ei3F3H1!v9%Fi3G3H1!tr%Gi3H3H1!tG%H!sx$li3I3H1!tM%Ii3J2r!s2%Ji3K2q!s2%Ki3L2H!tW%Li3M2H!uw%Mi3N2H!t\%!$5<$ki3O2H!t<%Oi3P1r!s1$Pi3Q1q!s1$Qi3R2H!vE%Ri3S2H!t]%Si3T2H!u8%!$6&$ji3U1!tt$3UO:Q!$0n5!,cw,O2S>AeQ!s&'44Q;_Q;aQ;cQ;xQ!$%L&!#oo$BQ!,b0+Q5}p,3FpSQ;}Q:\!$R;~!$R;d!#LXVYQ2cQ!&IL'!#BvF::!#Bv'!,IJYQ5d!$=1,>!#kI+>B!#;=,!+?c~!+?cR!s+$!$=?%!z&8!,QI-O2S>CeQ!s&'!z&,dQ;w!z&+Q;{Q;|Q3A!$0=5!z&%<0Q<4Q<6Q<7Q<9Q<;Q<=Q<>Q<@Q!$+q1<XQ<ZQ<[Q<\Q<]Q<^Q<_Q<`Q<aQ!#|@1<MQ<OQ<PQ<QQ<RQ<SQ<TQ<UQ<VQ!$#k1<BQ<DQ<EQ<FQ<GQ<HQ<IQ<JQ<KQ!$'>1<cQ<gQ<hQ<jQ<kQ<mQ<nQ<oQ<pQ!#z11<rQ<uQ<vQ<xQ<yQ<zQ<{Q<|Q<}Q!#w41=0Q=2Q=3Q=4Q=5Q=6Q=7Q=8Q=9Q!#tUC!#sn>!#s/>!#rH>!#qa?!#pz+Q=MQ=NQ=OQ=PQ=QQ=RQ=TQ=UQ=VQ=WQ=XQ=YQ=ZQ!#mV~!#mVI!#gY,\Q=j!#i@+!#kv'!#j1'!#i~+lQ!#k<4>D!sn&!s/+!#hd4!sJw!#iABS>E!#5|'!#g<D!#e#D!#bjD!#a=D!#_o\!#_%R32!#_%$!#^h6!#R~^!s+$!/8l$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$!#R2K>6Q>7Q>8Q>9Q!#P;02:O2Q!#P&,!#LD~!#LD4Q!#K1~!s+$j!s+$k!s+$l!s+$m!s+$!wa%o!s+$p!vk$q!s+$!#JLC!sL$!,}<$t!sRHu!s+$v!sRHw!s+$x!sRH!,tz$!#IlC!s+${!s+$|!s+$}!s+$~pB!#IK+!s2$!#D2$!#DD$!#DV$!#D~$!#FO$!#H{%!s2$!#E\$!#En$!#GZ$!wh$3!wh$!#HS&!s2$!wn$3!wn$3!wn$3!wn$3!wn$!#H'&!s2$!wt$3D!s+$E!s+$F!s+$G!s+$!#G[%!s2$I!s+$J!s+$K!s+$L!s+$M!s+$!#G6%!s2$O!s+$P!s+$Q!s+$R!s+$S!s+$!#Fl%!s2$!#Fg8!,a{-O2S>FeQ!s&'!#?c+eQ;v!&TD/!$QG6f0!,aG-O!%y9%S>G!#GI3!,a,+!#GI~!#GI~!#GI,!,i8B!&RJ$!#FlR6[!#FU%6Z!#FU~!#FUl!&R?&!yx6j!yx1HeQ!s&'!yx,fQ;u!y>-2FAQ7VQ!,X^$6m!y:$F!%lq&mO2S>I!$sP`!%Y[$!,_]'!$sP;1!%ao+5D!-AW,>J!#O5~!#O5~!#O5A!#>C$!&Rh+2O2O3S>K!#kCNKQ6b!#kC-2YQ7WO3S>L!#OYWf0!,^\$>M!#OS+M!wU$!sC%7VO2S>N!|%12FA!#OY~!#OYb!,O]$O2S>OeQ!s&'!{u,gQ;t!{u6~!{u0>IQ!zE~!zE~!zEF!&Yq'!#VTG@!z/+!yy^8O2S>P!yy,P!yy%!yo~!yov!,G5%O2S>QeQ!s&'!yo,hQ;s!&8~+!#=2/!+y]$!&/W-!#=3%N!#]V~!#]V~!#]VG7!#yNH!%Za$!#4~+QO3S>R!z'V72!yy%:o!z6%2AO2S>S!y{2!,V^~!,V^B!s+$!y{,!%y&&!z'5:s!#=p0TeQ!s&'!z0,iQ;r!y|5!%nf,!y|~!y|~!y|R:!$-]H!%jW$!ynX:!'5,%;4Q!yd~!ydd!y\5;6!y\1UeQ!s&'!y\,jQ;q!y\6u!y\~!y\~!y\\!$<sH!%QV$!y\X;G!y\&H!y\~!y\xJ!y\1VeQ!s&'!y\,kQ;p!y\5!%=o,!y\~!y\~!y\R!%D['!y\BQ!y\]!'57%;X!y\~!y\xY!y\1WeQ!s&'!y\,lQ;o!#qA3z!#qAf!#pov!#r=L!#qA~!#qA~!#qA~!#qA~!#qAb!#nb~!#nb~!#nb^7O!#nW~!#nW~!#nW63q!#nW~!#nW~!#nW~!#nW~!#nW~!#nW~!#nW~!#nW~!#nW\!,Gs-O2S>XeQ!s&'!#<y+mQ;n!&s;/!#nW<K!#nR+!#nO33r!#_?,S!#_?~!#_?~QQ!,N[B!&qO$!#nJR7l!#nJ&l!#^Q$!#nE~!#nEa!&qL&!yf6~!#^X'YeQ!s&'80!ya%!,5+<g01bKS>Z!sv&!%JO$;_Q;bQ;yO3S>[O3S>\eQ>\Q2jQ2I!%@z$>]Q>[!$N{$>]g01cQQ47g01dXS>!#vq$!s%:5GO1S>_O!,oS2>`Q2lQ48Q2k!s/,4o!s8?2GQ2k!%K%-S>aQ48Q5iQ8VO1g01f0S>b!-|V'1S>c!sF-Q>bQ4mO1!s90!sG4x!sG2bQ56!s95:!smB5!{G$G!s9'!%M-4S>dg01g!'I&$!,t;-!s22!s+/!s/$3o!ve1!/to7S>fQ8YQ9Mg01hAQ12Q4:O2Q;\O5S>gO7S>hQ!xW%idQ>ig01hap,2fxQ47Q>^Q>`Q>aQ>d!sk%Q;\!,0B$:Q4;Q4<Q4=Q>fQ5lQ>fO1S>jp!/%r$ilS>kg01k?!wI$!uO2!,v@1!s8/<Q:l!u=7!uG/lO1S>mQ48Q8VQ4B!#Kb$!s4&!t;/!v[7!vC;n!si,BQ4E!s40F!s40G!s40H!s40I!s40J!s40K!s4,}!s/&5H!s/':!sA'z!s8'6!s8'AQ8R!%64$>o!su-R!t'0S!s40T!s40U!s4'g01lHQ5>Q8QO2!t638Q!s/'S!sb-Z!sp0[!s40\!s40]!s40^!s4,e!s~7a!sT0b!|0%!|,$3!s$aS>p!,7w$mPS>qg01nVS>r!'~@%!#Q~&!vr%14!,5d$>sO2!+/:$>qQ!sR&7!sR+>o!sB3!#{{%!ss15D!sk5!#Ys+8RO4Q2GQ>q!uX,S>tQ>_Q!+1w2c!{#1!s%~!s%H!-$Zd!s$%S>u!s?;vO!+5g814Q>uO1S>w!sE+!+5^7!sF/!+5M6!vn5!tA$!tP-xO!+5n6!s=85!t=/!+5n-!s=8G!sk84D!s=9!z0'!sB7E!s=9F!s=9!tF:H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!+>38!s$c!t<$QQ9R!s/'U!s/'X!s/'[!s/'!#6K$QQ5A!s/'@!s/'E!sJ'h!s/'k!s/'n!s/'qQ2GQ9Q!#7H-y!t]7!%jq$9QO2S>zQ!+8v$!t2%5A!v=%!s=0@!s=%2GQ>z!t&%Q>y!sn&;_Q8VO2S>{Q8X!s4%Q;mQ5H!sn&!s=/l!/Yv+!sB4gQ5:!s=6fQ56!s=6eQ4x!s=6d!t/>cQ4m!s=6!#H/+!uW%{!#=W59S>|Q83!#K'%2jQ8Ug01o\S>}Q2I!,W<$2S>~Q8XQ!s9,Q!s[$O4S?0!#K1%~g020e!#El+2l!#Eo%>gQ!,X+&8Q?0O3dQ2m!t7$5Q>jO2f6f5f4f3f2Q5xQ>]Q>[!s+$!#Lf+f0O3i3V1lpB013Vf1Q>hf0O6ONQ5eg021fQ88Q85O2S?1Q?1Q2og022RS?2Q4>g023WQ>|O1S?3f0!$t>$5fQ88O1S?4Q!'>w%24[S?5f0g025bg026jQ8Yg0282O2Q?3O2O2Q4oO3S?6Q!,Uq&f!&}F$!,Uz$f1O2S?7O3S?!0Xn+13P!t\%95!%rW,>|O4S?9g02:9S?:!s@$3RNGg02;AS?;p,2fxp,1RQ!#I$$Q>kO5S?<Q!sA&f0!,SY'g02<B!uT$O2O1S?=g02=DS?>!,SE$Mg02>K!sF%3S??!sp$O4!$vS$S?@i3W1R!vu$WS?AO2Q5eQ?1Q?A!s/'1Q2oQ!tq-Q!tT3>lO1S?Bg02?NS?CQ!s%'!&RT$Sg02@PS?D!#<,&!,Pn+?EO3S?F!%ro$!%ZK%!,\~$ZO1O1S?GO2S?HO1Q!sd,Q1y!,QH&6TO2S?IO2S?JO3!sl3!#Jq$YO1S?K!st%LO2S?MO1S?N!sw9!0\/%:O2S?OO2S?PO2S?Q!t&5<Q!sz'RO2S?SO1S?T!sz?>sO2S?UO2S?VO2S?WO3S?X!xC&YO!,ZX-6f0!,\Z,6O1!,]>$?ZO2!w3$nO1S?[!,YU/!sY03!sG$\!s\&]!s\$!,o[%!s[=1!s[$^!s[&_O2Q:S!sT=50O1S?`!sT&a!tg%1:O1S?b!s\5G!sF%3rO1S?c!s|==tO1S?d!s|&e!s\&zO1S?f!ue>EO1S?g!s\&h!ue&!,_t'Q!~='Q?5f0Q48Q?4Q?Z!s/']!s/'_!s/'a!s/&8C!s/'!vB+>O1S?i!t8$!sT'e!sK'G!s8'hQ2GQ?4O1S?j!#6h33!#3H'kQ!#3%/QO2!s$1i3X2R'!}M$XS?lO2S?mf0!}F$@!}F$2Q4>Q?3f!xC&?4Q!#4D-3f1O2Q?7!#lL&!#46'Q?9!~&;1Q?=Q!~~0Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT2!sL9=Q?BQ!#6\25lQ7dO1Q?EO3Q:wQ?JO3Q;:Q?QO3Q;MQ!#3o$n!t%&S?o!&79'!t4<!,f$'>mO2O1Q!#9>'Q>tO3!tsB>!ts$!t>'!v}%ef0O1Q?o!05u%7dQ12!sf;?!u[9!sh%!uZ>!t?+012Ff0Q49!$>6$!tu@!t5+F!s}'S?p!t$'S?q!v_,r!t-&g02AMS?sQ5f!,tv$ff1O1!#4I%5ff2O1f1f0!,uE':^f3f2O!s/&1O2O3S?!0OJ%!sI,!#?%$!s/$!/%7$!ss%3O1!sA$!%8S&?uQ?t!sB&4O1!t$$!sB&g02Akf2!tJ%f0!#rr'0012!s-%0i3Y2b2pB013Yi3Z2b1!s2$Z!vQ$SS?vQ!uM4?u!|$$Y!s+$!-CC$SS?wf0Q6yQ87Q6yQ>f!#6w%xQ>j!$X2%>f!%8F&!'>r$Q?xO!s1'>jO2O3d!01L$3US?y!}M'!su,g02BOS?z!s7%O2dO3Q>jO3S?{Q5x!#Db$Q85!xJ1!#Ag+f0!#Af,|!xa+A!xa$!x7'i3[1b!uw$[f1Q?xf0!yC3!#B`,?x!sx-}!sx+@!sx0Q?vQ!v:2l!v:&~Q?B!v:'l!v:3~!v:+?B!v:1@0!v:1lQ8;Q!v5&l!v5%?BO3S@1!v5&?B!v54!t|,Cf0!t{,!up,~!up5!sZ,BQ?~Q!{c/C2Q?1Q?lfCQ3C!|k;C!v6$X!v6'!#=N-CQ?ZO2Q?[O3S@2!sA3!#@:1S@3!sH3!#@#&S@!s~4aO2Q?bO3S@5!sA28GO2Q?cO3S@6!s\3eO2Q?fO3S@7!sA3!#?13S@!#=x$k!sM,E!#9@6QS@9O2S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2Q?yQ?{Q38!wx$x!w~4!zv,E!vl0!x#%Q@0Q@1!sd'~!xd>Ff0!sc4!#yR$!#yF@!,dv$5DO2S@@!,dv+!$]N$!/1s$T!%B10S@A!,dv/5D!,dv3@B!/1s0TO2S@C!$,4,0S@DQ1v!#Ga&?UO2S@EQ8f!sX&!s7%F!s4'V!tP3G!#{BA!#{l-!t5-OO2S@H!t5-!s7$I!s4'P!t53J!#|3;!0qO%!xh$KQ1LQ2<!vM&?O!sl3L!0qG0:!vM5M!sH&@I!vB1N!#}C0v!#L~/@OQ8fQ@!'|H&?I!tF3P!tt&>sO2S@Q!xK,>s!xK+?U!s\3R!t|0>s!t|5S!t|'F!t|1!$CC$!$#5=!$W`A!%ZG'!$fV'?G!%Q},!$#+D!#6m%!$WY%!sc%!#~~+!$CZ~!$CZOi3\!/a,&!$0/$\i3]!s8'!$0;$]i3^!s8&4!%?$$^i3_!s8'!$1=$_i3`!s8'!$1I$`i3a!s8'!$1U$ai3b!s8'!#9d$b!vD'LQ?HO3!#C1%:L!#C13!#3a+GQ?~!#Az/!#C,&JO3Q?N!#B}$?T!#B}4!#4/G@@Q@AQ@BQ@DQ@EQ!~9P@HQ!}Z>@KQ@LQ@MQ!|V2@OQ@PQ@QQ@RQ@SQ!zvbz!zv7L!zvV;G!zv&L!zv~!zv_p!zj$!s+$]!s+$^!s+$_!s+$`!s+$ap!yz0uQ?M!yz,u!yz>H!yz-p!yw+!yo~!yo~!yoi;>!yo7R!yoWW!yo&R!yo~!yo~!yo5;8Q?S!yo+;8!yo>I!yo'q!yl+!#PT35Q?Sf0O!uv$3UQ?M!s3/H!s3/B!s3->j!s3-3CQ@2Q@?g02CLS@U!#Ej+!#`o1Q?z!s7-O2dO3S@VQ?4eS@WO2S@X!#fm-CjS@YQ>pQ@WO2!#TS$[f?Q@WO1!#jt%?[O2S@ZO!#XD&@XQ?[O3!#JG&[Q85!s@%f0!s?$!#E-&ZQ86fDQ?ZO2f0O6i3c1!$BP$c!uB$3Q@>Q!u=4?\!u8,?\!u3&[!u3%\O2S@]!#VS+!u-&\!u-&!#Ie'f?Q@\!u5+!#I|+2S@^!u<,]!#cR/!uC%!s8+!uJ/!sM-!uQ'^!uQ&]!uQ%!uL-4Q@=!uL6^!uL-^!uL&_!uL%`O2S@a!uL4`!uL&:Sf?Q@`!uE+:SO2S@b!u>,a!#e5$!u7%:S!u0/:S!u%,b!u%&_!u%45Q@<!u%6`!u%-`!u%&c!u%%dO2S@e!u%4d!yW'bf?Q@d!yW,bO2S@f!u%,eQ?b!yW,b!yW0b!u%,f!u%&a!u%46Q@;!u%58F!u%,8F!u%&g!u%%hO2S@i!u%4h!u%'cf?Q@h!u%,cO2S@j!u%,iQ?c!u%,c!u%0c!u%,j!u%%8G!u%47Q@:!w+6d!w+-d!u%&k!u%%lO2S@m!u%4l!u%'ff?Q@l!u%,fO2S@n!u%,mQ?f!u%,f!u%0f!u%,n!w+&e!u%48Q@9!u%6g!u%-g!u%&o!u%%pO2S@q!u%4p!}X-!#Ra%f?Q@p!}Z0!#Rz&2S@r!u;,q!#kI1!}^,!s:&Q!}`2!sQ+!uV'r!uV&h!uV/f!&j45i3d3Hms!sG$d!#6s$!s25i3e4__rc!s4$e!t2$di3f4Hinv!s4$f!$Ri&111!$Ri3013Ui3g3Hfr!s3$g!sSEh2H!#vP$h!sRC!s+$X!$T8'!sL-12P000i3i1e!u-$ii3j5Hacc!uc%ji3k4Hac!uK%ki3l4Hso!$Qt$li3m4Hfb!#JA$mi3n3Hvb!s3$ni3o5Hpin!sl%oi3p4Hsc!sP%pi3q3Hs!sy%qi3r3D!$U+%ri3s4AmN'!s4$s!#xh<!#^t,5lg02DnO1!#^{'Q!#u@5@VO2!sQ%FG!#tO5@[!#tn?@!#tX9@c!#[T%!s>3g!#[Q%!s>3k!#[N%!s>3o!#sVG@V!s/'[!s/'!#sV&@c!#sM/8B!#5E,B!#`S$!sF/?i!}_-i!sF/@k!s/'g!s/'oQ!#si=!#sfA!z7%O2ei3t3R!xU&t!s+%i3u3D!%kE%ui3v4AmS!sG%vi3w3R!%jF%wi3x3R!sN&x!s9%!s2%i3y4AmS!yD%yi3z3Hw!#h=$zi3{3Hf!s3%{o").
Qed.
End Hc.

(** +0x8f4, crc32's return a0 = c1: check := c1, the reloads (t4 := s6), to +0x920 *)
Section HcRet.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FK c1 left : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw c1.
  Hypothesis H19 : getr R 19 = zw ((S + 40) / 2 ^ 3 + 2147450880).
  Hypothesis H26 : getr R 20 = zw (S + 40).
  Hypothesis H22 : getr R 22 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hc1 : 0 <= c1 < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis WS : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma itm_hc_ret :
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_K) M s6a_rom)
                 (mkst R' (zw itm_F) (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 c1)) s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 1 = zw (S + 8)
      /\ getr R' 29 = zw left /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 30; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H10 H19 H26 H22 HFA HS HSa HFK Hc1 Hl DS AmS Zs C424 C432 C440 C456 C472 C480 WS
    FpF FpS FpSs.
    unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32. rewrite shadow_of_div in R32. unfold SHB in R32.
    pose proof AmS as AmS2. unfold LayoutA.amem_rng, SHB in AmS2.
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (D32 : 0 <= (S + 40) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold itm_K, itm_F.
    symexF s6a_segs itmF_C 30%nat [true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 38%nat); RVal (EVar 35%nat);
       RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 39%nat); (19, EVar 40%nat); (20, EVar 41%nat);
       (22, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 2^60); (39%nat, 2^64); (40%nat, 2^60); (41%nat, 2^48); (42%nat, 2^64)]
      NoRegions [FA; FK; S + 8; S + 28; S + 108; S + 56; (S + 8) / 2 ^ 3 + 2147450880; c1;
                 (S + 40) / 2 ^ 3 + 2147450880; S + 40; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x8f4))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMHCRET" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMHCRET" T end; fail]|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|]. split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End HcRet.

(** +0x93c: bits := 0, hold := 0, mode := OS (slot 488 - 26), into OS's loop entry +0x95c *)
Section Mode.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma itm_mode :
    exists R', mstepsF s6a_segs RNG (mkst R (zw itm_F) M s6a_rom)
                 (mkst R' (zw ios_Q) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16183)) s6a_rom)
      /\ getr R' 19 = zw 0 /\ getr R' 20 = zw 0
      /\ (forall q, reg_in q [11; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8. rewrite shadow_of_div in R8. unfold SHB in R8.
    unfold itm_F, ios_Q.
    symexF s6a_segs itmQ_C 10%nat [true] [RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (1, EVar 33%nat); (30, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60)]
      NoRegions [FA; S + 8; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x920))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-TMMODE" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-TMMODE" T end; fail]|].
    split; [rg HR (19%bv : reg) ltac:(reflexivity)|]. split; [rg HR (20%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Mode.
End FXG.

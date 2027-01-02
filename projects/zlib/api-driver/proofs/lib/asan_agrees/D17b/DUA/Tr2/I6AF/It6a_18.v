(*                             speed edition (proof only, statements SAME):      step 3 (text-local LiaFastL ed.4), a text-local #[local] symexF_acc_hook0 fast path, and both runs by a text-local symexF_open (one sentence per assertion; the access closer after one context cut to Z arithmetic and rng facts, the plain closer as its fallback); c16 worst sentence 1.75 s u, was 4.44 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table after the main loop (            +0x9e4 .. +0xab8): the final
   incomplete entry (huff <> 0: op 64, bits len - drop, val 0 at next + huff, three checked stores), then the
   write-back: *table += 4 used (shadow_of (&table) checked again, slot 24) and *bits = root (its shadow byte through
   a2, set at +0x1e0), a0 = 0. ITMEM's next / bits cells take the new values. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1 It6a_7 It6a_8.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_It6a_18 () := KReplay.lz_vm "#$UaC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr24I6AF5ItFpA4fi_SC9!svULibA5ExecF3rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!v=n5fi_SsC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!x5rF!unrFs!swrs1!uhrI!v}=sub!u4rIsC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!{w>N02I45stdpp9bitvector;definitions2bv00I!sg+4Init9Datatypes6option00C:!uVT8ZlibSpec6zmodel6ZIface3arrI!}x?!t\35Logic2eq00C8!tTUPropExec4getrK!v&D!~T-!tL-4True01C!se@4BvWf!#55U2E1:SymEx2Expr2zwC;!yca7ShadowA3SHB!zWh6ItMemA5ITMEM!{n=mul!t=k6a_73SVM!xz83and00!tV<2le!#8q?1!s`>t!vNo6ITM_sh!x=k4shz0!tnc3D6A6Segs6a8s6a_segs!}#:x00I!#=C_7mstepsF!}obmkst!umn7s6a_rom!#5K;4bool00!~$Y9!~$%Tac6reg_inK!t5<list!#?q-!sF81K!tuA2!zoo7ITM_map!uqY6MemRel6mapped!|Wpib_amS!|WdLayoutA8amem_rng!#4\n6SVin_bK!#:[:!x7C1!t[n14SVin!x4`9!s7$_ou!#5ho3ITWC!#7y7notK!#?lB2!uH`5cells!t3<3na!}D?!sE$1!#A=l7arr_get!sxrle!xea4cell!shZSymAux6f!w-$!{4n89SVM_!s|s74dflA!swpl!swr3EX!svqBSA!z-f8Inft!s?$it_match!#B/;7div_mo!#Qn<6modulo!sF<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#>d;:comparison!#Eb=7!sL%e!sG<>pow!uW$nonnegI!#KD<!t3=:pow!sf&C4!sJ&9micr!uO$9SatDivModCZ_!vF$!sP$!t?+!sW4:ZM!s1';!t8%!y>$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#Zw>1Z03!t6K5!sOK7!vVN1I!#D=@!wJ76VarMap1t!u28!sD,1!sD@2I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF4K!uHL1!z4>5PExpr!sI8!st13Op2!x38!sp2!#JS=!v>$!t8J5!t8E7!vDF7!t<I!v@F!uqF!w}G6!sJF3!z@<8B!sJ&!sH6!}m-CZ!sT$Checker_sound!sXA=!sX0!sR6!|}&4f!{h5!#8W$5False!#^`:or00!y/,5Lists7ListDef6Forall02I!#Cb[Ex28sidecond!#R|Z!sn+c_denot!#Sjb3mkEC!#I%;app!#TscNoVals!smc2F!#VMc3F0'K!x'i5K!#c'b4e!#45$!sni1!uNj1K!#jS?5Instr;branch_!sX$2!tHj3!sn`6region01!#Ny_<cell_read_at!#Sk78eq_ind_r!#H]<of_nat!sF<9mod_small!#``^3rdn!#jFded!#V/C1!#pT:?!s<26BvBase=bytes_le_to_Z!#bRf9!#f:$Sym6sh0_r!#L1<7add_0_r!x$86!x$%!t`q<sh_apart_sub!#9/B1!#8?_9scs!#8@h=!t^%_of_rev!#_T73and!t~[!t7,7pins_ok!#Ea<prod!#jAW!#5Z60K!t6A1!|?evv!v2c8vb_goals!v3<3nat!#jYd8f!t6&!x3drg!so$I!#7Ef!#A&`7flat_ok!#@=<snd!t0`6sok!t/@fst!#5gJ>Riscv!sE+8store_ok!#90<to_na!~=d>symex_!t=+!#GK4;ZifyClasses;rew_if!~i$!#G:2Peano2le!#Pz7!sk/5mkrel!uO34Znat5Nat2Z6inj_le!#~;@;bv_unsigned!t?B7!u+&!sMB9and_morph!#=c8!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!#\sBdiv!#\s0!#36c!~E&!#36V!#zN,6acc_!#pFW!sk-<rng_acc_litZ!uOY7!uO%F7accs_ok!sla8run_accsC=!uNU!#gq37!#sg$83FXG6itC18b!x+c4RVal!skc;entry_state!#5X;6length!vna<symexF!#UH$!#In_9sym!u$%!#LqZ!#?,39!#;0`s!vd$00K!slg!uJk3I!w'j!#=W`3run!$9o=N00!#8p@5bv_eq!#?&`reg!~o]!we+_reg!#B9dchanged!sndsr_pins!uJ`5sr_i!#Atainv!vyc4s_pc!sh`9mem!#M?^!v-+_log!#TRU7CatExec6wbytes!#SFRZ_to_le_!sc$!$/19x01C>!tgT!#:$@4Walk<ITM_bt!#Dk$!t1y=ITM_nx!t2'!#}2m9!vQ$8_eqK!#gk?!#s4/3!#[,;tra!|ab6s!$,v$!~=b:!$:d$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*      step 3 (    , text-local): LiaFastL ed.4's lia_fast for this text only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed. *)
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.

Lemma bytes4_eq : forall a b, a mod 2 ^ 32 = b mod 2 ^ 32 -> Z_to_le_bytes 4 a = Z_to_le_bytes 4 b.
Proof.
  intros a b H. cbn [Z_to_le_bytes]. rewrite !Z.shiftr_div_pow2 by lia.
  f_equal; [|f_equal; [|f_equal; [|f_equal]]]; apply bv8_mod; Z.to_euclidean_division_equations; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC18a: cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0xa90))] [].
Definition itC18b : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0xac4))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (shl32 1 (t_curr st))).
Local Notation NXT := (S + 1384 + 4 * nx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac zrw :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  rewrite ?zaluw_srl_small by lia; rewrite ?zaluw_sll_small by lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.

(* sh_sep with the shadow byte's end as symex writes it, x / 8 + SHB + 1 *)
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

(** *table's and *bits's stores *)
Lemma ITM_nxt_store : forall CB m cnt wk tb nxt bt' SV v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' SV -> SVin SV -> a = S + 160 -> bs = Z_to_le_bytes 8 v ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb v bt' SV.
Proof.
  intros CB m cnt wk tb nxt bt' SV v a bs H HSV -> ->.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (Hlen : length (Z_to_le_bytes 8 v) = 8%nat) by apply length_Z_to_le_bytes.
  unfold ITMEM. split.
  { apply agree_out_wbytes; [exact AG | lia | rewrite Hlen; lia |]. rewrite Hlen. unfold ITW. apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split; [apply cells_write_other; [exact Cw | ..]; rewrite ?Hlen; lia|]. split; [exact Lw|]. split; [exact Bw|].
  split; [apply cells_write_other; [exact Ct | ..]; rewrite ?Hlen; lia|]. split; [exact Lt|]. split; [exact Bt|].
  split; [apply cells_write_other; [exact Cc | ..]; rewrite ?Hlen; lia|]. split; [exact Lc|]. split; [exact Bc|].
  split; [apply cell_write_same; lia|].
  split; [apply cell_write_other; [exact Cb | ..]; rewrite ?Hlen; lia|].
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros [[o w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin).
  cbv beta iota in Fs, HSV |- *. apply cell_write_other; [exact Fs | ..]; rewrite ?Hlen; lia.
Qed.

Lemma ITM_bt_store : forall CB m cnt wk tb nxt bt' SV v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt' SV -> SVin SV -> a = pb -> bs = Z_to_le_bytes 4 v ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb nxt v SV.
Proof.
  intros CB m cnt wk tb nxt bt' SV v a bs H HSV -> ->.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (Hlen : length (Z_to_le_bytes 4 v) = 4%nat) by apply length_Z_to_le_bytes.
  unfold ITMEM. split.
  { apply agree_out_wbytes; [exact AG | lia | rewrite Hlen; lia |]. rewrite Hlen. unfold ITW.
    apply sub_franges_later. apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split; [apply cells_write_other; [exact Cw | ..]; rewrite ?Hlen; lia|]. split; [exact Lw|]. split; [exact Bw|].
  split; [apply cells_write_other; [exact Ct | ..]; rewrite ?Hlen; lia|]. split; [exact Lt|]. split; [exact Bt|].
  split; [apply cells_write_other; [exact Cc | ..]; rewrite ?Hlen; lia|]. split; [exact Lc|]. split; [exact Bc|].
  split; [apply cell_write_other; [exact Cn | ..]; rewrite ?Hlen; lia|].
  split; [apply cell_write_same; lia|].
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros [[o w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin).
  cbv beta iota in Fs, HSV |- *. apply cell_write_other; [exact Fs | ..]; rewrite ?Hlen; lia.
Qed.

(** FE at 1.4, +0xa34 -> +0xa90: a6 = used (slot 32); huff <> 0: the entry 64 / len - drop / 0 at next + huff (the
    bits byte is t1) *)
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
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
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc0 :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
(* the access goals after one context cut (Z arithmetic and rng facts only), the plain closer as the fallback *)
Local Ltac ob_isZ T :=
  lazymatch T with
  | ?A /\ ?B => ob_isZ A; ob_isZ B
  | @eq Z _ _ => idtac | ~ (@eq Z _ _) => idtac | Z.le _ _ => idtac | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac | Z.gt _ _ => idtac | rng _ _ _ => idtac
  end.
Local Ltac ob_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif ob_isZ T then fail else clear H
         end.
Local Ltac obF_acc := first [ solve [ ob_keep; obF_acc0 ] | obF_acc0 ].
Lemma blk_FE : forall st regs m,
  KM regs -> MSR S st regs -> getr regs 6 = zw (t_len st - t_drop st) ->
  IM65 m (t_count st) (t_work st) (t_tbl st) NXT bt (SVm st) ->
  0 <= t_drop st <= t_len st -> t_len st <= 15 -> 0 <= t_huff st < 65536 -> 0 <= t_next st ->
  (t_huff st <> 0 -> 0 <= t_next st + t_huff st < 1444) -> 0 <= t_used st < 65536 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0xa34)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0xa90)) : word) m' s6a_rom)
   /\ IM65 m' (t_count st) (t_work st)
          (if negb (t_huff st =? 0) then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0)
           else t_tbl st) NXT bt (SVm st)
   /\ getr R 16 = zw (t_used st)
   /\ (forall r, reg_in r [10; 11; 14; 16; 24]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros st regs m HK HSt H7 HM Hd Hl Hh Hn Hj Hu.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof AmS as AmS'.
  assert (HSVin : SVin (SVm st)) by (apply SVin_b; reflexivity).
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  destruct (SVM_cells _ _ _ _ _ _ _ _ _ Fs) as (_ & _ & _ & C32 & _).
  pose proof HSt as HSt'. destruct HSt' as (_ & _ & S24 & _ & S30).
  pose proof HK as HK'. destruct HK' as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K27 & K13 & K14 & K12 & K8 & K18 & K26 & K3 & K4).
  destruct (Z.eqb_spec (t_huff st) 0) as [E0|E0]; cbn [negb].
  - symexF s6a_segs itC18a 10%nat [true] [RVal (EVar 33%nat)] [(24, EVar 32%nat); (9, EVar 34%nat)]
      [(32%nat, 2^16); (33%nat, 2^16); (34%nat, 2^63)] NoRegions [t_huff st; t_used st; s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0xa34)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try cell_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FE-LEFT-0" G end.
    exists R, m. split; [exact Hms|]. split; [exact HM|]. split; [rg HR (16%bv : reg) | fr_weak Hfr].
  - specialize (Hj E0).
    symexF_open s6a_segs itC18a 30%nat [false; false; false; false]
      [RVal (EVar 35%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
      [(24, EVar 32%nat); (30, EVar 33%nat); (20, ELit 2147450880); (6, EVar 34%nat); (9, EVar 36%nat)]
      [(32%nat, 2^16); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^16); (36%nat, 2^63)] NoRegions
      [t_huff st; S + 1384 + 4 * t_next st; t_len st - t_drop st; t_used st; s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0xa34)) : word) m s6a_rom) R HR Hfr Hms.
    6: obF_acc.
    5: obF_sok.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: obF_sc.
    all: try change (2 ^ 2) with 4. all: try side. all: try sh_rd. all: try sh_sep. all: try cell_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FE-LEFT-1" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply (ITM_tb_store3 B); [exact HM | exact HSVin | lia | lia]|].
    split; [rg HR (16%bv : reg) | fr_weak Hfr].
Qed.

(** WB, +0xa90 -> +0xac4: *table += 4 used (a6), *bits = root, a0 = 0 *)
Lemma blk_WB : forall regs m cnt wk tb used low fill,
  getr regs 9 = zw s1 -> getr regs 19 = zw pb -> getr regs 20 = zw SHB -> getr regs 13 = zw root ->
  getr regs 12 = zw (pb / 2 ^ 3 + 2147450880) -> getr regs 16 = zw used ->
  IM65 m cnt wk tb NXT bt (SVM S F root ty used low fill) -> 0 <= used < 65536 -> 1 <= root <= 15 -> 0 <= nx < 1444 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0xa90)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m' s6a_rom)
   /\ IM65 m' cnt wk tb (S + 1384 + 4 * (nx + used)) root (SVM S F root ty used low fill)
   /\ getr R 10 = zw 0
   /\ (forall r, reg_in r [10; 11; 14]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_It6a_18 ()) [] "#1zLp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3p'4g0000p,3RNGp,1Sp,1Fp,2s1p,3FPIO5g001@S1!sI-g002BS11g002`S12Q!s%$g003ES13Q!s7'!s%-3Q13g003jS14O1O1S15O1S16!s2%7O1S18O1S19!s7%:O1!s$%S1;O3g004O!to>Q!tj'g005`S1<g006=S1=!tz&6ZS1>Q11!tX$!tM&?!s6$3!s6+@O2S1AO2S1B!sP'!s%M3!s%I!ui$C!t>%D!uX'!s$KS1E!s,%FO2S1G!ts$:O1S1H!v?$77!v?Gp,1F!uU7!wz%!v%&IO1S1JO1S1KO1S1LO1S1M!sA%N!t:$8G!t:GQ1<Q!wI$FQ!vw%OQ1FO2!tM$!t#$P!ss$9X!u/I2s1!sa$9O1S1Q!sa$:i!tVI!x=S!v%,RO1S1SO1S1TO1S1UO1S1V!wd9WO1S1Xg00<9S1Y!tCO3!s+'3!s2'!s>+!tU&ZO1S1[O1S1\!tK7!s$5Q1XO2!vB$<V!wrM!y0=2!th4!s+%!v>$]O1S1^!t]?S1_!xr&`!xr,!sq+!z-$aO1S1bO1S1cO1!u0$=gg00>SS1d!sI&eg00?1S1fQ1dQ1VO1S1gO1S1hO2S1iQ1hg00?TS1jQ!sI&S!tJ%kO1S1lpB1000S1mg00@6S1nQ!s%$g00ADS1oQ!s%$g00AbS1p!ss%B<S1qf7g00C=S1rQ1e!u/$!uf$sg00C`S1tg00D<S1u!sD$sO2dO3O2g00D_S1v!w4$O1O3Q!sz$Q1qf8Q!sp,3!ss$O1S1wQ1tQ!sk&w!sk&Q!sf$pb!sf19!sf'P!sY-P!sY,g00Ec!sY1:!tA1!yd$xO1S1y!si-y!tD/4root!sk1;!sk-!zI$z!sc-z!sc,!~U'2pb!xb&{!xb$S1|O1S1}!sz/<!sz-!|o$~!sz-~!sz,f7!y&&FoS20p,2M0!{6%2pb!{;+Q1Xf<f;f:f9!tR$<p,1S!{91!|x/J!w?$2!zf122O2S23g00HAS24!sd$RO1S25p,2nxO!sE$6p,2btg00H^S27!|g,!vS$p,2tyf8f7f6O7O=g00InS28g00JIS29g00JeS2:f9!y;$KCS2;f9!}e%2Q28Q29!tC$4O1!wL'2S2<Q29!s5&!sD$CO1S2=O2S2>!s\+2:!tq&S2?Q2;!s3$!|v1!s/+b!}T22@O2S2A!t`%_!v}/lop,5codes!w21p,4lensp,1BQ1Xf@f?f>f=Q!v9&Q!v4:!wd$O7f3OBQ!v1$M2S2Bg00N?S2Cf@!ww%;O4!uI$BQ2Cf@!x6%!#:S$UO1S2DO2S2EQ2DO4!sJ7!u[%\O1S2F!uS%GO2S2H!sW$!w'+!s^$A!t>6AQ!t&1AQ!sa+g00OSS2IQ1iQ1iQ2IQ1mQ1m!u@%OmS2JQ2C!#?n'Q5S2Kp,2fxfE!{L$g!wS13!zL-!#6n1!s%$!zW3L!wz1!s;%MQ1tO3S2NfDg00R6S2OO5Q!tF'1!tF4!xy4!s}9P!s}&Qf0Q2OO5S2R!vB&!}2?0fCfBfAQ1<Q23Q24Q25!w_$2nxf@O2O2O2!{&'!y6:!y]$O7O=Q28!#3'+1!#3',JO1S2S!tm&T!#3v$2:O1O3S2UQ1fQ1eO1S2VQ1pg00SIS2Wg00SiS2Xf0g00U0S2YQ2VQ2TQ!s/%!t&,aO1!t#$!s?46!s?&g00UPS2ZQ2VO1O3O3O3S2[!y/$V0S2\O3S2]!u-,3f1O2S2^Q1qfGf1O2O3!#9z$i201rpB1120!v5%i212m'pB0121O2i221R!s3$2O2f0!zG&C!zk6D!zk2D!zk,!sK,E!sK2E!sK'Q!{17Q!{+-!y_+IQ2NfH!xy$Q!xyJGfFfE!xy8D!xyHDfCfB!xy'2U!wy$!vz'!vq%K!vq/!vl/!vf'!va4G!v$2H!v$'g00VP!#5MUIfHfGfF!#5MBEfDfCO7f<!#5M&WdS2_fI!x@'3!uZ$!s7%FQ1NO3!s4&!vl$QO3!#4e'_fJ!s[3J!s[0J!s[/!xOMNQ2NfM!xOPLfKfJ!xO8I!xOH!vZ$!xO@P!xOO_fL!v83M!v80M!v81!sH$N!sH0N!sH,!vXMRQ2NfQ!vXPPfOfN!vX8M!vXHMfLfK!vX@T!vXQP!u}0Q!u},g00Xh!{~RO9g00Z;!wS'2S2`f0Q2`g00[L!uI;!v1$O7S2ag00\_S2bQ2Wg00]9S2cO2S2dO2g00]YQ2aO1fH!w%AUfTfSfR!}MCQfPfO!vf&g00^jS2eg00`1!s|5O4S2f!t@$fV!yv%1hg00aAS2g!w@$l!sC%0O1g00aZS2hQ1kO1S2iO3O1S2jQ!sO'fXf1O1Q!s?%!#8^&31x!wm$3!tY%b<S2kQ2CfV!#FD@[!#=Q12S2lQ1?g00c?S2mQ2mg00c^S2n!#=n$o!#>I3^!s?%p!#>8&qg00d=S2rQ1ofTO2O7Q!#<y%og00eOS2s!s@&Q2q!v$&o!zF$9Q2:f0O2S2tQ2;f0Q2qO2O2S2u!sE+Q!s}%Vf1O3S2vO2Q2;Q2v!#F{%!v&'41i!v&$!|Y%!u}&23Q25Q!uI$Q2oO1S2wO1S2xQ2@!s|&S!t{0Q!tv%SO2Q2@!tv0!tl'@!tl%y!tl3U!tl%z!tl&zQ1>Q1?Q!#EM${!tw,!tr6E!sO$oQ1~!sr'!tb7UO2Q1~!tb71~!tb%|!tb3W!tb%}!tb&}!vP0!tW+g00faS2~!yO1NO2S30!vY'!s%%xO1S31O1S32O1S33O1S34Q26O5!tH$!sh%!#O$$2x!|R$O5g00gcS35Q2C!{y$fV!|f;RfQfPO7!#H<$!s$7!#6\LZQ2NfY!#6\OXfW!ut$!#6\4UO!#6\FUfTfSO7S36!#6_=\!#6_NeQ!#3B&X!#3B&Q!~o/[!~o4!~j+!yr&YQ!~6$Q2oQ2q!y&'O2S37!yu5!s>$8!}T0!}84Y!yf$39O2S3:Q2;Q39!yi9!tN,!}6%!|~-V!{B7V!|~2!|l4X!tH%;!{0%3;Q!|a?Y!|a6XO2S3<!tH5!s>$=!|g0!|U4Z!tK%>!tK&>!uj&S3?!tN4!{i$YQ30Q!|#4Y!|#2Q!{z-YQ36!{^?!xj4\!xjDZ!xj0!uq13=!xV2!u@6!sk'!x/-!yM138!wy5!y++!we?Z!we6Y!y+7Y!#5H1!w_4[!w_%@!w_&@!zK;!wF$Z!w\8Z!w\>Z!~J;VfUfT!#4X<!#4VL^Q2Nf]!#4VO\f[fZ!#4V7Y!tL%!#4VAYfXfWO7S3A!#4V=`!#4VM!zX2^!zXD]!#4D5[O2S3B!xq5!s>$C!#4D@]!xt%DO2S3E!xw$D!#4D?]!#4D5Z!z>7Z!#4DB\!tH%F!z>&F!{]@]!{]6\O2S3G!tH5!s>$H!{cA^!tK%I!tK&I!#4D'J!{f9]!{f8]!{f>]Q3A!{J=!uN'^!#3o0!uD03H!#3o2J!v;9^!#3o0!xx03C!#3o5!xW'!w8?^!w86]!xW7]!#3oB_!w2%K!w2&K!#3o?^!w/8^!w/>^!}c;ZfYfX!#3o:!#3mLbQ2Nfa!#3mO`f_f^!#3m7]!tL%!#3mA]f\f[O7S3L!#3m=d!#AEN!xA$`!#3B5^O2S3M!xD5_O2S3N!#3B@a!xG%OO2S3P!xJ$O!#3B?a!zf1!tD6^!#3;B`!tA%Q!yb&Q!{%@a!{%6`!{%7`O2S3R!{+Ab!tH%S!tH&S!#38'T!{/9a!{/8a!{/>aQ3L!zk;!~,+R!~r3T!ur9b!#7N5_!ur13N!~y6!x6'!vv?b!vv6a!vv7a!~yCc!vs%U!vs&U!~y@b!vp8b!vp>b!|o;^f]f\!~y9!~wMfQ2Nfe!~wPdfcfb!~w8a!tL%!~wBaf`f_O7S3V!~w>h!#?fN!wt-bO2S3W!~QAe!ww%XO2S3Y!wz$X!~Q@e!zE6b!zE2W!~QAd!tA%Z!y:&Z!zY@e!zY6d!zY7d!zYCf!tE%[!tE&[!~N+\!z\9e!z\8e!z\>eQ3V!z@9!~;+\!u\9f!vt6c!u\7c!#6N6!x#+!vg?f!vg6e!t17e!vgCg!vg%]!vg&]!~B@f!vd8f!vd>f!|:;bfaf`!~B7!~@MjQ2Nfi!~@Phfgff!~@8eO!~@GefdfcO7S3^!~@>l!~@O!}}7h!wZ%_O2S3`!w]$_!}}@i!z/6f!x|7f!z/8!t1'!z/?i!z/6h!t17h!z/Cj!uS%a!z/&a!z/@i!z/8i!z/>iQ3^!yk7!u?'j!vJ6g!u?7g!#@{Bi!u?%b!u?&b!v^@j!v^6iO2S3c!tH5i!vaCk!tH%d!tH&d!va@j!va8j!va>j!{d;ffefd!}j5!}hMnQ2Nfm!}hPlfkfj!}h8iO!}hGifhfgO7S3e!}h>p!#H{Sl!#GS0!x46j!yVCl!x4%f!x4&f!yV@m!yV6l!zu7l!ySCn!tE%g!tE&g!yS@m!yS8m!yS>mQ3e!y75!tr1k!v9Cm!tr%h!tr&h!v9@n!v96m!v97mO2S3i!v<Ao!tH%j!tH&j!v<@n!v<8n!v<>n!ze;jfifh!|i3!|gMrQ2Nfq!|gPpfofn!|g8mO!|gGmflfkO7S3k!|g>t!#FkS3i!y1Ap!wg%l!wg&l!y1@q!y16p!y17p!|DCr!tE%m!tE&m!y-@q!y-8q!y->qQ3k!xj3!uw:q!tX%n!tX&n!uw@r!uw6q!uw7q!uwCs!tE%oO2S3p!tH$o!uz@r!uz8r!uz>r!z$;nfmfl!|&1!|$MvQ2Nfu!|$Ptfsfr!|$8qO!|$GqfpfoO7S3q!|$>x!#DSQ!#C1$!w@'!xb?u!xb6t!xb7t!xbCv!xb%r!z%&r!x_@u!x_8u!x_>uQ3q!xC1!u9'v!u96u!u97u!u9Cw!u9%s!u9&s!u9@v!u98v!u9>v!xr;rfqfp!zr/!zpMzQ2Nfy!zpPxfwfv!zp8u!zpHuftfsO7S3t!zp>|!#A[Sx!x56w!x57x!x5Cz!x5%u!x5&u!x5@y!x58y!x5>yQ3t!wq/!tl1y!tlC{!tl%!$14%3v!tl@z!tl8z!tl>z!w};vfuft!y{,!yyM~Q2Nf}!yyP|f{fz!yy8y!yyHyfxfwO7S3w!yy=p+01A!#^]Y{!wkC~!wk%x!wk&x!wk@}!wk8}!wk>}Q3w!wO,!tR9p+01@!tU%y!tU&y!tU@~!tU8~!tU>~!wF;zfyfx!yB'!y@Lp+01CQ2Np+01B!yFO!x9$!uf%~!yL8}!yLH}f|f{O7S3z!yLAE!#<<Q!w`7B!w`%{!w`&{!w`?!v-%!wc6!s?$!wf=!s^&z!wM'!s\-C!su;C!suAC!vZ;~f}f|!x`%!x^PG!x^&F!x^SEp+01D!tb%!xa6!ur$!xdG!vb%!yW+O7S3|!xmAI!#:9N!vv'E!w7;F!w7AFQ3|O4!x+2G!sZAG!ua>C!uf,O7O4!wrPK!wr&J!wrSIp+01H!ti%!wr:F!wrKFp!xk+O7S3}!wrAM!wrWI!v}AJQ3}O4g00hg!s:+K!t};G!u&,f0O:!x50K!uw%s!$um$SO1S3~O2S40Q34g00j=S41!so$O1!yK2!s`-!sX$2!sX%kNS43!sXD1!$e4$44O2S45Q34Q!$sB$30!$l]$46!$l]$47!sj<2DO2S48Q34!uZ$!t:@LO1O2S49!tq%l_!y>&tyO2S4:!sa?2F!sa%;!sa%mo!sa0<!tD@7!sa%=!uU$Y!$Iz$!wb&O!$tl$4!sH%>!sm@VO1S4?O2S4@!uc&F!u$@p!s{%A!u$%o?S4B!wVGM!s]%C!t2&E!sS@2Q1cO1O1S4!wL$EQ34Q30O5!sV;8!t'%FQ34p,1FO5!{h%!s$3!t@0LQ!zD$Q!z?;LQ!z2$Q!z,;LQ!yp%!yZ4LQ!yM+H!sA59!sZ$:!s?5;!s?$<!s?5!xO$!x34LQ!wv+G!sA5A!sZ$B!u0<C!xY:LQ!w37LQ!vyB!#6bOP!#6b%O!#6bR!s\$M!t_%!#6b9K!t^%!#6bDKp+01Jp+01I!$]=>p+01R!#6_VN!ytBO!ytBO!yt;O!yt,K!sA5!yt9O!yt;O!yt;O!yt,J!sA5!yt@O!yt,I!sA5!yt6O!ytE!sj-P!vWBP!vW;P!vW,L!sA5!vW9P!vW;P!vW;P!vW,K!sA5!vW@P!vW,J!sA5!vW6P!vWA!}KPT!}K&S!}KSRp+01Q!t]%!}K:O!t^%!}KEOp!~D+!}KCV!}KWR!yRBS!yR;S!yR,O!sA5!yR9S!yR;S!yR;S!yR,N!sA5!yR@S!yR,M!sA5!yR6S!yRC!sh-T!v5;T!v5,P!sA5!v59T!v5;T!v5;T!v5,O!sA5!v5@T!v5,N!sA5!v56T!v5?!|_PX!|_&W!|_SVp+01U!t[%!|_:SO!|_JSp!}X+!|_CZ!|_WV!y0;W!y0,S!sA5!y09W!y0;W!y0;W!y0,R!sA5!y0@W!y0,Q!sA5!y06W!y0A!sf-X!ur,T!t%2X!ur;X!ur;X!ur;X!ur,S!sA5!ur@X!ur,R!sA5!ur6X!ur=!{zP\!{z&[!{zSZp+01Y!tY%!{z:WO!{zJWp!|s+!{zC^!{zWZ!xm,V!v|2[!xm;[!xm;[!xm;[!xm,!t46!xm@[!xm,U!sA5!xm6[!xm?!sd-\!uU;\!uU;\!uU;\!uU,W!sA5!uU@\!uU,V!sA5!uU6\!uU;!{BP`!{B&_!{BS^p+01]!tW%!{B:[!{BK[p!|;+!{BCb!{BW^!xP;_!xP;_!xP;_!xP,Z!sA5!xP@_!xP,Y!sA5!xP6_!xP=!sb-`!u:;`!u:;`!u:,[!sA5!u:@`!u:,Z!sA5!u:6`!u:9!zbPd!zb&c!zbSbp+01a!tU%!zb:_!zbK_p!{[+!zbCf!zbWb!x5;c!x5;c!x5,^!sA5!x5@c!x5,]!sA5!x56c!x5;!s`-d!tw;d!tw,_!sA5!tw@d!tw,^!sA5!tw6d!tw7!z+Ph!z+&g!z+Sfp+01e!tS%!z+:c!z+Kcp!z}+!z+Cj!z+Wf!wr;g!wr,b!sA5!wr@g!wr,a!sA5!wr6g!wr9!s^-h!t\,c!sy2h!t\Bh!t\,b!sA5!t\6h!t\5!yNPl!yN&k!yNSjp+01i!tQ%!yN:g!yNKgp!zG+!yNCn!yNWj!wW,e!vt2k!wWBk!wW,!sa6!wW6k!wW7!s\-l!t?Bl!t?,f!sA5!t?6l!t?3!xnO20!xn&o!xnSnp+01m!tO%!xn:k!xnKkp!yg+!xnB22!xnWn!w:Bo!w:,i!sA5!w:6o!w:5!sZ,20!su,j!su120!su720!su1!x/P4!x/%23!x/R22p+021!tM%!x/:o!x/Ko!y$,!x/C6!x/V22!vp,l!vp23!vp83!vp3!sX-4!sX84!sX/!wHP8!wH&7!wHS6p+025!tK%!wH923!wHJ23!xA,!wHC:!wHW6!vS87!vS/g010TS4G!#~7+H!%2\&oQ1AQ2:O3S4IO1S4J!s<&3!z9%4Q1AQ46O2g0115S4K!si,L!ty,S4Mg011US4N!sF,OQ2;Q2:!s4&P!un$9Q2:Q4LO2Q2;Q4L!sB$O!$4y%S4Qg012<S4R!sk,SQ2;!tp&2S4T!sk$!s7$!sk%9Q4L!sB$!sk,Ug012cS4V!sk,WQ4I!uM&46!uc$!sS'Xg013IS4Y!sS,Z!sS-LQ30!sS,[Q46!s=&1oQ4!$0i%!s\%\Q!vX'!s<&!vZ'1{O2Q4K!sR/]!vW/^Q4N!sC/_Q!vI0!$of%4]!vI2`Q4R!s]/aQ!v;0]!v;&]!v;2bQ4V!s]/c!uc,1{!v80dQ4Y!sP/e!v5-!%4/$!sR,fQ1{!s?%!v7%Q!%xQ&4g!v5+!s:$!v3+`!v3$!sN,h!v1/iQ4N!sA,j!v/1!$_b%4h!v/2kQ4R!s[,l!v,1h!v,&h!v,2mQ4V!s[,n!v'-`!v'0oQ4Y!sN,p!v%-hQ1_!sN,qQ1`!s='!y8%!&%G&4r!y7-1F!v%-O!y6&!sP+s!v&/t!y5$!sB+u!v'1!$PM%4s!v'2v!y4$!s\+w!v+1s!v+&s!v+2x!y3$!s\+y!v,-O!v,0z!y2$!sO+{!v--sp,1F!sP,|Q1O!s>%!v/+S!s\&}!v//S!v/-B!v/'!sP'~!v/-50!v/%!sB&51!v/1~!v/&~!v/152!v/%!s\'3!v/1~!v/&~!v/154!v/%!s\'5!v/-B!v//56!v/%!sO'7!v/-~p,1S!sP,8Q1B!s>%Q1of5Q2bg013oS59g014US5:!#61&O2Q4PeS5;O1S5<!t|$!%V:&!sD$S5=f=Q!sE%>!uy+f8!ux$f8!sL+?fE!sL&@!sL,!%HM$f@!sL+AfM!sL&B!sL,H!sL%H!sL+CfU!sL&D!sL,P!sL%P!sL+Eg0156S5FQ!&68%!%\n$!&4{$5GO1S5HO2S5I!#8o&?O2S5J!x2&5!tD%!s?$>Q1?!s7$S5KO!$Fp+!vh$L!sV&!sd%Mg015^S5Ng016:S5O!s`%f1O3pB0000i252HapB0125S5PQ5MQ5N!tA'!t'/!sF$Qg016^S5!yK&~O2S5S!sT%!x>$2S5T!tN'!sC$U!z@'K!sX-V!u&3WQ!sx$F!$;\$5X!sx+FO2S5Y!sj&!sC%Z!sx/!sX'[!sx3\!sx$2!$<W&5]!sy'2s1O2S5^Q!so0!sO,_!sp3`Q1ti267__sat27pB2126i27!s7&8!s7$7i28!s7&9!s7$8i29!s7%30!s7$9i2:!s7&1!s7$:S5aQ5Np-0!s%%Q!&0N&!s%&2Yg017OS5bg018;S5cg018gS5dQ1og019PS5e!sO$!%]m,34O1S5fO1S5gO1S5hO1S5iO2S5jQ!s_':9S5k!s1&b!s-%;C!$=c&5lQ!s|%5gO2S5mO3S5n!sa%!s?&34O2S5o!s:1!sa$pg01;aS5q!s{%<JS5r!sD$~O2!sO&2nO2S5sO3S5tO3S5u!%y9$g01=3S5vO2S5wQ2YQ5bQ5c!t105hO2S5x!s:'m!sC02oO2S5yQ!s{%zO3O3Q!st%{!st'!s/+!t-5!v9&Q!u_22mQ2n!v3%|!t$&}!t$-~!t$4!s/+~!t1K5fO2S60!vj13O2S61Q!v:%S62!tB,63!tBFw!sJ<63Q2ZQ5b!%}O&!s$=g01=_S64!sS$g01>?S65Q1oQ!s+-g01>]S66Q1oO1f3g01?;S67Q1of5O2S68O4f2Q!s7%4O2S69O4f1Q!sW&O4g01?YS6:!s5$g01@7S6;g01@[S6<!s;'AFS6=g01AeS6>Q6>g01BES6?g01BeS6@Q!sQ&Q6=Q!sG$Q!sB$CIS6A!sB;mS6B!u6%DXS6C!xY$:O2S6Dg01E;S6Eg01EbS6FQ1oQ1[O2S6G!t~$FES6HO7Q!t&9Q!s}$Q6Gg01FeS6Ig01GLS6J!s<$!t6$1?O2S6KQ1dQ1!&@$&O3S6LO4Q6HO7O7Q2hQ6>O1Q6;!t29;!uM:GoS6M!sY9!t|@Lg01HSS6NQ6D!tT'6S6O!tW,!se>g01I:S6P!sp$!vM%!&C~%2S6Q!uk'NO2S6RO3S6SQ6NQ!sU$g01I]S6T!tR%!sc'!y>$UO3S6VQ6GO3!t_'8!v5Bg01J@S6W!uvV!u2/RO2S6XQ!tz%YQ6E!s?'ZO2S6Z!t\&!swHZ!us'QO2S6[O3S6\!sw$X!xY+S6]!x\D!uHW!t6%Q!t|O!wq+;O2S6^O3S6_!sl$Z!t|-`!t|xY!t|O_!va4a!tcD@!tcVDQ6I!us,S6b!smY!wP%!~^%!~S$5G!~N%c!t$+dg01JdS6e!sn7f!}A$fO7S6g!~yF!u`]!vp'S6h!smY!x4%!uM,iQ!uH:8O6S6j!#5@G!uE]!yd'S6k!smY_!uE2l!uE;9O6S6m!uE1!u-ZE!}C'U!}C'FO2S6nO3S6o!tX+p!soBo!uw$!z1+gO3S6q!sd+rO7S6sO8!s$1g01KH!s{,?O2S6tg01Kjf0f2Q2dQ1pQ2Wg01L\f0f2O2Q2cO3dg01MHQ1oQ2:f1O3O4S6ui2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1pB012>i2?4__x!#`\$?i2@4__x3!s4$@i2A4__x4!s4$Ai2B4__x5!s4$Bi2C4__p!sl%Ci2D4__p!sl%Di2E4__p!sl%E!#H<<!#Nt&4O2S6vQ2;f4!#Nw&6wQ4Ig01MgS6x!#J5%6y!#RP&<f3!#;%%z!#T['f!s]${f6!#TP,6|g01NDS6}Q29Q1<f4!s]&~f5!#Sn$1<f5!#9#$70f4!tI$71Q!sV+6!sB&2f4!sV+4!#7Y$73!t9$2S74!sV0NO2S75!t-1!sV$6!sV'7!#UE%!#S$$S78!v$&1<f8!t>&9Q5KO2f:O!#mK%!sJ2NO2!sG%<!sG:!t?$!#P[$f>!sJ'!#P2%!sG$FO2S7!%{U%7;!#R<%4?O2S7<!#Vu+!s+P12>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!$z8'5V!#fp$7=!s7'[!s7&>!s7'_!s7&?fSp,2s1!#iO$1SfTf2fYp,4HdFs!s,$S!s,&Fp,3Hs1p,2HFp,2HSO@i2F7__arith!{m$Fi2G;liafast_de!|9%Gi2H2H!#PK$Hi2I2H5!s2$Ii2J3H1!#PS$Ji2K3H2!s3%Ki2L3H26!s3$Li2M2r3!s2$Mi2N2q!s2%Ni2O3H!#Q\%Oi2P3H!#Qz%Pi2Q3H!#R@%Q!sk'R3H2!tG%Ri2S2r2!s2$Si2T2q!s2%Ti2U3H24!s3$Ui2V3H2!t:%Vi2W3H2!sM%W!tr'X3H1!t@%Xi2Y2r!u3%Yi2Z2q!s2%Zi2[3H1!tX%[i2\3H1!tR%\i2]3H1!t:%]!s+$Ji2^3H1!vG%^i2_2r!s2%_i2`2q!s2%`i2a2H!tD%ai2b2H!t'%bi2c2H!vP%c!s+$Ii2d2H!t/%d!s+$0i2e1q!s1$ei2f2H!uS%fi2g2H!uR%gi2h2H!u3%!xA%Hi2i1H!s1$i!#_n,7O2S7@Q2;Q47Q7<O2S7AO2Q4\Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ4eQ!#gk2HQ4MQ4OQ4QQ4SQ4UQ4WQ4XQ4ZQ!#kN2gQ4iQ4jQ4kQ4lQ4mQ4nQ4oQ4pQ!#ef2rQ4tQ4uQ4vQ4wQ4xQ4yQ4zQ4{Q!#c/2}Q50Q51Q52Q53Q54Q55Q56Q57Q!#`P0Q5<Q5=Q5>Q5?Q5@Q5AQ5BQ5CQ5DQ5EQ!#XH@1o!#UY82mQ5iO1S7BO2S7C!sB'k!s+$lQ5xO3S7DQ!#S8-7E!#T9<x!sg361O3S7FQ!#V?$!si+G!si&!s/,E!s/4!sJ=!tG+!u#+7D!s/&61Q!#VP$!t9+H!sv=H!s/4!sJ~!sJ'!uVF!sJB!#VnH!s$CQ!#W1%Q!#W+3Q68f3!#VS+S7If2Q69O4S7Jf!sV2!#WQ%6!#W;%6O2S7KO4f6!sf,O4Q!#W8%!#Emr!#PZ'xO2S7!#UG&S7M!saA7LQ6IQ!#UwcQ!#U#I!ts'SO2S7N!#T\'Q6VQ7LO3S7O!tW'!#TABQ!#R<E!#P`Da!#Q&v!uO0!#RY'!&J<1SO1S7P!&`^'7QO2S7RO3S7S!#QbG!t3B3Q!t'/TO2S7UO3S7V!xWM!zG:!#Qb<dQ6jO7S7W!t']!#P,<iQ6mO7S7X!t']!#Nk<!#N>;:O6S7Y!#N>G!#MPQdQ1DO1O3S7!#U]'7[O7!#MR2O8Q6tQ6upB212;!s+$<!s+$=!#LA$!#L9$!#L1$!#L%$!#Ky&j4__x6!s4$j!#L#$!#Kw$!#KoA!#Kr-5!#sh$5!#Ko&7\Q!#K^&f6Q1<Q6{f7!#KI+Q71Q74Q77Q6}!sL&!#JG%7QO2!&sZ%!s:,TO2!&[-';Q!&p}$S7]!#IR+9!#J?%^!#Iv2!sJ1NO2S7_!#Iv1!sJ2;!#Jc&@!#J?39!#J?%`!#J?%`!#J?%11!wh$S7aO2S7b!#JGY!#JMHj!#JS77=Q7>Q!#J%%pb!#J-Npb!#J43B!yM$F!s+$G!#Dr$!#Eg$!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!sJ-R!s+$S!s+$T!s+$U!s+$V!s+$W!sz-X!s+$Y!s+$Z!s+$[!s+$\!s+$!#H8%!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#Gk%!s+$!#Ge%!s+$e!s+$!#Um$g!s+$!#GN%!s+$!#GI,1|O2S7cQ2;Q1|Q7bO2S7dO2S7eg01N^S7fg01O?S7gg01PGS7h!$7?%:g01QMS7ip+02;g01RQS7j!|>$Y!$3E$s1!s1+pb!s1'!$9\%Y!|j$|!s/&47!sE&+026!s:&30!s/&26Q2ZQ1o!#@e$S7k!#@8-g01RnS7l!s0$T5S7mg01U8S7nO4S7oO3S7pg01V<S7qg01WDS7r!&VW0!s%O7BO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87Q44Q34Q!tw2!sC%8O1S89O1S8:O1S8;O1S8<O4S8=Q2YQ7gQ7qQ8<Q2:!s\$nO1g01XLS8>Q2:O1O4S8?!sO%g01YTQ2\g01Z\Q!sF&Q!sN-@!sw-7Q4D!ta0!tG%AO1S8BO1S8CO4S8D!sX-CQ2:!sX,!sK%EO1S8FO4S8G!tR+[Ng01\VS8HQ7rQ!uK%I!zV$!%:N%3S8JQ8H!sx'~O3S8KO2S8L!t<-I!ug-!u:/M!sJ&8@Q2ZQ7g!sv%NO3S8OO3S8PO3S8QO3S8RO3S8SO3S8Tg01]\S8U!{N'!$uj'Q47fSg01^fS8V!zu&1o!$0/&7f0O3i2k1zpB012k!#N3$!{#$!#Hc$!#G{+7Q1of1O2S8W!#F}+!#;sBNQ!#bu'!#;I@!tb,1<f0!#7t$8XQ8XO3!#6y$f0Q46O!#SD$!#5V%Q4K!uD$!&an$4Q3~g01_DS8Y!$$q$8ZO2O2S8[O2g01_dS8\Q47Q8[!u\=!uR/!#?~9s!#?'+s!#=oB!#<w-Q8XO2S8]Q2;Q8X!#U-$8^!#:f11!up&_O2S8`!sQ$_Q!#]w1!v''f3O2!v,/O3O6O8Q2IQ64!&j3$8aQ8aQ!%]O%jQ8aO1S8bg01`GS8c!yA&;!'2i$g01aGS8dQ!#5r$<Q!#5mf7Q!#5O0Q7lO3Q7mQ7nO4S8eQ87O2S8fQ44O2O1Q34O4g01bKQ8af0O2S8g!#?X&g01bmS8hf0O1Q8dQ8eQ8!va$iO3O2i2l2bs!w;$lO2eQ!#8?+Q7oQ8=O4eQ7f!}0$pQ8?Q8SQ!{t/2IQ!vJ/8bQ!v=+<Q1v!&TP$!$'p%4Q!tc,Q!t^&2:O!wS$!tM%!|Y%S8jg01cjS8k!tZ'!$4L$;Q3!$b@$!#X0'!zHZ!#ob\U!#F+&8!#G[;3O6S8mO7S8n!#O{I!#Qv$!t%,o!#FuGCS8p!uy'!#Dr&!xh$q!#3s$r!#FE%!s3$s!#Bk3CS8tf0!#DU'!w$&!#DW%Q7=O2S8u!$P'$2HSO3S8v!|B/S8wQ1tQ5N!#5F4!#UD$!#5AI!vu%^!#5AA!$<H&;O2f!#A$$Fi2m7!#fS%!s7$mS8x!#^8-!y1p8m!yKY!#sy'^O3S8y!#uN08z!yY;4O6S8{O7O7S8|!y[+8z!y-I!#LW%!u|,8f1!#J,+0!#mI$8}!xW$S8~f2O2O2S90!sG&1!sG%91!$?G2>!#Hu-!#Ho$!w]$!$?A%92!yD,4S93!yD094!#91H!w'WU!#x+0RO3S95!w''96!sdA95Q6IQ8y!#Uo+!#:6Hf0!vk&NO2S97O2S9!};$97Q8}!#9l%12>f0!v<$!#<l/O:Q1<Q47!$5-$99g01e?S9:Q47O1S9;O6!#6U>!#9l%Q8i!$Im$!#6^@!#8>%!#AZ%2O3S9<!#6n+!#8=3?!#8=0@Q8RQ2b!uk$:O2!t%'d!sR$!sz'S9=Q9=O3!ss4@O4eS9>!sv-DQ8QQ!#BI-!$[H%Q30f3!#9N%3!#TB$!t8$30f0O3!#B?B!#B5J95Q6NQ!y1+!#B5J97Q97!#B'+!x>5S9?Q!$\P$8[O2Q8\!s1%!#:Cx8l!s@<zQ8mO7O7S9@!$%ee!|Q-A!|QG!$%>'O7!#4UI!#:Z'8q!s+$~f1!#48$B!#C`2!|r$CO2S9D!|r$C!#C`5!#4K$f0Q7=!#:T-9E!}10!#Cp'!|mDfQ4D!#B9'!|h=!td$F!#@S-!{n4D!|c1GQ8P!{R0!#AzF!tS:26!#Au4!|o/!%kY&Q26fd!tC&26!{B,26!|o7!zn6!#lR%7Q1of2O2!$DX-S9G!#>&IPQ!#;Z/!$Cb$!x`$HO3Q!$?T%!s<%5O2S9IQ6QO3O3S9J!}p$J!}pH!s+$?!u>&!#M0&!#7S$22O2!$j1$!z%'KQ9K!~:'!s+$?f0!$jJ$,1S!#JD0Q4KQ26!~B+!s1$!#vi>!#q\$!#up+q!s+$r!uU,LQ5mO3S9M!sH'!$Nt'pQ5sO3S9NO!#tk'9O!sw99LQ5xO3!s:'y!s`&P!s^+Q!s^&!s/,!sp4!tP,|!se&R!se+S!se4!s/+S!s/4!sJ>O!sJ=O!#tvJ!#tV8!zR$3O2!#tH&9T!z\1U!#sz}!$:i'9V!sVBQQ6I!{C'@O2!s^+!#mDF!$E_~U!#p}G!#F9%!$EF,9X!tcxY!tcU!$EF,9Y!#r5w!#Hs86O6S9Z!tF%[!#rPwf!t'%\!t'Z!#>i?!$Cl2!#>f\!#7<&S9]!#>fAJ!#>f3!#rHc!#r4E28Q8sQ2;f1!}0$S9^O2!$<u%6z!$=C0QO2S9_f3!#8j$`!sL&7!$B3%!sL$2!#M4%af5!sL%b!$=i+5!#@8%cf3!sV+3!sV&d!sV'e!#T\+7O2S9f!#NY+7!tP$!#q`$8!sT%gQ28Q!sJ2!t2$h!$>5,S9i!s{,6O2S9j!sW,6!#U++S9k!#sM+!#B>&!s{%!#;`,!tH&lO2S9mQ2;Q9lQ!$>$U!#rS<!#rG:!#r@,!#<o%p+01l!$=LH>!#Cm51<Q30!#M|%nQ9:Q30O1S9o!#MwH9F!#Mw&!#D0@F!#wo$!#D,;G!#D,0LQ8O!#D,/!yU'Q1|!%}M,9pf0!y['Q30Q3~O2S9q!sN&!uJ%r!w[%!#C{$!sx$1|!sx,9pQ3!si&9qf0!sR-!#M`c!$Ly2!'q'$!'}S$9sO2O3!$&|,o!sL-!uR&tO3S9u!#NFQ1<f0Q9sO2Q1<Q8X!sv,!#i_,1{!#i_1!#D-+{!sb$S9vQ9pO3g01e`S9wQ1oQ9v!vS+f0!vR-Q1|!vS,g01f!#^c&!s,+2pbQ30Q9qp!%\H&W!#Gl/!#D78!$;X'|O3S9xQ5s!#BL'y!#AJ&!s/~!s/I!#BpHS9z!yS+!#BGE!#@WC!#?<D!#=yE!#?^VQ!zo-UQ7RO3S9{!#?lG!sa3UO3S9|!#?z,}!#<S`U!#E?1~!#E?F!#]f,S:0!#<PZ!{+0!#;+'2Q1NO2!#;%0QO2!#a}%:!$Rq&9_f1!|X&1!$S5%:!#<f'~!#<@&9af4O2S:3O2S:4!$/`+4!t#%!$/`/!s:'!$/`%S:!%<f$9f4f5O2S:6!$0|$73!#:JA!#:87f0!#9u-pb!#VB$!$,6;O8S:7!#3p-S:8!#6VG96!#5FD98!#5#&!#\[4!#7cj95!#7=%3~O2S:9O3S::Q6E!yQ,S:;!#d:E9Q1<Q97!sm&<Q8}O2S:=!u7=O<Q9pf0O!$O<$iQ9rQ9:Q1|O1S:>O6Q9nQ9oO6!#;]+!#bM%IO2S:?!#8D+!sA-CO2S:@!#=D$!#;y&:@!$zw$1<Q:?!sA&!#=35L!#=30MQ8N!#<9+8jQ!#t13!y3%+01fQ8wQ8xQ94Q:8O:Q9rQ!u6$!#\JF!#>w$IO2!#fA9!#ez?M!#ez2!$$z%Q9>g01gWS:A!sB%O2O6!s$1g01h8S:B!sv/!$%i%=Q8TO3O4S:CeQ:Cg01i?!sm$!tK';Q8eO3Q!$&@+!s/%!$&R'!$'#&!$'t&Q!$+O'!sS,?!t<,!$'#'!#9G1:Df0O4Q!tr+;Q8eQ:DO4S:EeQ:Eg01jMS:F!~r$h!%Do%=!'zi&sQ1t!~z%GQ!+3a-!#}`%!sV4w!sV+H!+3Q-S:I!sY<P!sY+J!x=$F!sW%K!sW<y!sW+L!+3?0S:M!s[<z!s[+NQ1}O3S:O!sR<~!sR+PQ1vp+028!t,%QQ5NO2S:RO2S:SO2S:TO2S:UO2p+025Q:FQ:IQ:Up+024!s4$KQ:Tp+023!s4$MQ:Sp+022!s4$OQ:Rp+021!s4$QQ5Np!%Ni$tO4!s$,!tt,!wI$Q!$%N'=!$%Ng8!$%N?:VQ87O2!xa1!xI$Q8dQ:VQ7rQ88O1S:W!sL4J!sL,8>!xE$S:X!sL4L!sr19O1S:Y!sL4N!sr-I!sD4P!sj1AO1S:Z!sL&5N!#4W$!s$%S:[eQ:[eg01jhQ:V!vf%2Yg01l0S:\!$'d$lPS:]O2S:^g01mXS:_Q1oQ:]Q1sQ87O4Q2YQ:^Q!s=,wQ:W!s=6PQ:X!s=6yQ:Y!s=6zQ8I!s=6~Q:ZO4Q2ZQ:^!~=1S:`O3S:aeQ:aQ:FQ28Q5^!+7,$s1!$?1$:b!#QR%!#QU%!}G%2S:c!sN%pb!sN&dO2S:e!sQ1!|f%2S:f!sS$!ya%1~O2S:gO2S:hQ28Q7!s['!$`u+!sw$iO2S:j!sw0+029O2S:kQ2;!s3$!$FX&!sy$lO2S:mO2S:n!s\/Q30O2S:oQ2;Q30!t'&pO2S:q!sM026O2S:rQ2;Q26!sM&sO2S:t!}j&uO2S:vO2S:wO2S:xO2S:yO2S:zO!}E$5^Q:b!#>K%8pQ!$'R12s1!#VJ+Q7?O2S:{!#@o%3Hs!~|$|!#?=4!$%p~!$%pZ[O3S:}!$%p/Q!$%R%:~!$0/IUQ6IQ!$P8+;0!$&#iQO2S;!$%^$!#F}%;2!#\X$7b!$%q@?!$%q&!%@?$;3!wc/4S;4!#Ai/!#7C$eQ:z!s/$cQ:d!#n8N!#Q#'!$e~$xO2S;5O3S;6Q!#lX+;7!s^&!s/~!s/J!#l|Q!#Q/f!$^'~!$^'>6UQ6NQ!$]KI!sS&!$\s+S;8!#ig\9Z!$\W_f!$\8_j!sd-8o!#g/~!#g/+!#QQ-2O2Q:3O2S;9!#QJ+!#R1%9d!#Qf%;:!#QG+3!#gI$7!~Q$;!#QJ'!s='TO2S;<O!sx$=Q28Q9f!%QJ$!s0$:!s0+<!t1%!#f{%;>!#e%y8u!#8[,!+4h$!#8Z&>O2S;?Q!#8]'!$X_$!#RR%!$X^L!#eF/S;@!#4>1!#4GG;5!#4--A!~`'!s/8!~r1S;B!~]p!|V\9ZQ6gO7S;C!{s[jQ7XO7S;D!sgZ7Y!t%<!$E9;;O6S;E!#3H$F!tF+;0!}:oi2n4__p!%20$ni2o4__p!%20$oi2p4__p!$e5$p!yKB!}m%!|}%1!#\o$!#[]/!s:'!#[]&;GQ28f6!{g&70!#oa$;Hf7!~3%IQ28f9!sE&9c!sE&J!#pY%;KQ28f<!sd'6!#=s$=!sB%L!#\P%b!#orE!}cJ!s+$n!s+$o!s+$p!#ox$92Q7>!$AV'FO2S;MQ7?Q!#>h'!}n7!}`8?S;N!#?45hQ:y!s/$fQ:g!$M#~!$M#99t!#~%08m!#8a1!$8RP2!+[['f0O2f1O2Q!$K{6f0Q2>!%tY&+020O!$E>/!$<bym!#fbG!$+K$=!$+K'!#<O-!#F]D!#ps%~!se,!v`Qf1!#of$!tO$!#FD%1~!$;j92<!vb=!yv%7eQ:x!s/$cQ7d!yvzp!yL16p!$RWI;O!$>{,]!yC%`!u_5S;Pf0Q7dQ1{f5!y?~!y?/7[O7S;Q!uJ+7[!x6V!$]~$b!#4c$R!$]c&b!$A#:c!uW6!#3+%jQ:w!x4$@Q:i!#P}%;OQ!v7%AQ46f6!v72!%4qM!%5mL!%5C~!%5Co!#:d;1!%5L93!wj$S!#Ni3pO3S;TQ!%br-;U!#AF&U!#AF-!$:t1!$:]$!%0#55Q68O4f5!%/ue7M!#IvH!s=:!%-kJSQ6NQ!%-Rp!#Bc;!s@;dQ!%Og2!#B|jiQ!#Ba$!u&[!#Ca8<O6S;V!#DAT=O6!t[07[!#NQcB!#4H%B!#NW,B012n!s+$o!s+$pi2q4__p7!s4$q!|VI8Q6vf5O2Q6|Q71!#CU-72!$5,,!#CO/5!#CO,Q28f?Q28Q9k!%$`&;!$5A%FO2!#CeH!#CkB!%KO5!s+$!#Cq/!s+$q!#Cw-!#Ck&Q2;f!%|F$!%KP@!%$4~!%$4~!%$4v!#:Q%nQ:v!s/$kQ:m!#=>yo!#F,ct!#Ey?;p!#x}$X!#qa$!s5$1!#F%~!#F%N!#EB'X!#F%Z!%7,-TO1!%lx-!#@ySf0!'IP%!#F1$:l!#F1:!#lC&;!vr=!yX&qQ:u!s/$oQ:p!w-b!$q{,9A!uVP8rQ9D!uA5Q!$pV1;W!#l&d!$m;,!#Nr@5!#jg/!#jdX90!$_j&!#jB=Q9!w_7tQ5N!s/$rQ:s!#BX4Q!#BL>!$X<&61O3!#\e-X!#B3&!s/\!#h}8!#]6N!}B99V!#ezH!$;\~!$;\+!#?79bQ6fO7S;!sg\h!%F5$;Z!sgZ8l!%Eq$;!$SJ+9]!#gwsB012n!z&=8Q8sf4O2Q9`Q9bQ!$Nc$9ff9!#fw';!s0&jf=O2Q9m!#?GI!#?MB!#?G5!#f}$;?Q:{Q2A!$M'8o!$M'H?!}:/!#LXJ!}/;5p!}/1\!|Q'\!#L<7!|E]ZQ!$^Ti!zp:fQ!%Mz^!#{V<iQ!%LZ2!t$P;E!|1<zQ;V!#=;L!$Y^$!#84,!|VtB!#Iv+!s+$!#InE28f4Q9^!|q%28f7Q28Q;H!$Vl$Q28f:!s7$Jf;!s7'=!#Iq&3!%Kc/;!$WZ%5!$WZ-6!sB$!#fV~!#Ic@?!}]C!%mz2!#;c1!$6B0!$6F&!$,D&g01n8S;]!$6H%>!$6Hg9!$6H?;^Q86O2S;_!w:%;!#\n$O!$1U/Q;]Q;^Q88O2S;!%Og%;`!sO>9O2S;!+>i%;a!#cs$!sO8:O2S;!+<y%;b!sx>;O2S;c!sO&c!sO>AO2S;!+<Q%;dQ:l!sO;BO2S;e!sO&e!sx>EO2S;!+8=%;f!sO'!$7g0O2O2S;geQ;geg01o<Q;^Q2YQ:\g020ES;hQ1oO2S;iQ:_Q!s4$Q86Q7b!$6X$!s=08!s=99Q1~O4S;j!s@4:!sW9;!s=9AQ:l!s=6B!sT9E!s=&ZQ;iO1S;k!#Au2S;lO2S;meQ;m!%87$eQ5Neg020!$>P&?!{-h:!{-?Q;kO2S;neQ;nQ:Fg021mS;o!$E2%?!tW&@!tWh;!|_ApQ:_g0235S;qQ2WQ8HQ!%Nz$2GO3S;rQ2\O4S;sO4S;tQ28Q!tu-!sc$Q!s^,<Q!%La/;u!sc&vO4S;w!sc?K!sP&xO4S;y!sP?J!sP&zO4S;{!t_A:WQ2:Q25O3S;|!s^&}O4S;~!tZBcO4S<0O4S<1!sP>;|!sP&2O4S<!$A[$S<4O2S<5O2S<6O2S<7O2S<8!$;c$!}^%4!&&7'!xB&GO2Q7<O2!#Oyl!#S3@!&2U644O2O3S<9!#S9V!%Br&Q1<f1!sq%!#N@5Q!$=qr!$<VK!%'a1G!$g0$E!$rR,!#Q$W;!$\X&!x2-!#Q/;!$<%3!#7^'!$T$$;p!%Lj$<:!v_&!t&%Q<:!t',O2eg024;S<;Q;pQ;rO2eQ2Wp-0g025@S<<!zX'sO3g025]S<=!zy-g026aS<>!sL-S<?O4Q!sv%<?O2n010!s#$20101eQ;teQ:FQ;wQ<8!%M80!&^@$!tr$47!$XN,7<O2S<@!$lD'!#rD$<@!#rD78!#\k~!#\k-r!#E|Ku!y00S<A!#\+T!%Tt$!$[l$_!v94B!y:5f0Q7@!v-6O4Q99Q!%Aq$!yE5!st$C!$\N0<C!t>2O2e!xM&;u!yE+Q!y@,vO3Q!y;0Q!y6,vO3S<D!y6,D!y66w!y6%yQ<7!%8L0!y6'9q!un&EO2S<F!y+,:oQ<EQ!#\V~!#\V2!$b$$!xJ-G!#\Y\!$b?$C!$`\$!uW%H!#\dIS<IO4!$b/'!xG6CO2S<J!$vL$<K!xJ,J!t<,O2S<L!xH'8K!xH7x!xH>xO3S<M!xH,M!xH6y!xH%{Q<6!$wm/!xH,p!uo&N!~K0cQ<N!~K3dQ1{f7!~Kp!$$[,!}ZR;RQ!};;c!tv6O4!$ds+!wr5IO2S<O!};2O!};<8J!wq7z!wq>zO3S<P!wq,P!wq6{!wq%~Q<5!wq%!#DQ$!#7M0!#De%5O2S<Q!x$&RO2S<S!}J-cQ<RQ!$AmI!$@{~!$@{7!$@\D!$@=D!$??,!#>sH9I!#>k1S<T!#Wb~!$?_F;GQ;IQ;KQ;L!#?i%5!xG&U!#?l0!#VlsQ!$=K0S<VO4!yr,:O2S<WQ9!$^`%1!|A8:WO2S<X!sT&Y!|D,X!u:$!#55'Z!#:W'|!|B7}!|B>}O3S<[!|B,[!|B6~!|B$<1Q<4!#:W2<F!u,,3~O2S<\Q!&QC%27>S<]!tD&@Q1v!,V8$28>S<^Q1YQ3!&zU%1S<_O4Q2cO!$xF%!|q'28!#;@$!#Tl$!t$'Q!s{+?Q1v!%20$<`!%1Y$2cO3S<a!#J?c!%SFD9AQ<G!#IsQ!%R5$9DQ<H!#Il7!%Q`0!w:$\Q<a!%e<jEQ:!#Kz&!u';Q<\!%e4&!s+$mg028^S<b!w8+!%P^$;WQ<I!tf%g029mS<cg02:XS<d!%w='3!%<G&!#8-$!y5&eg02;2S<f!#W-%<dQ8YQ29g02;WS<g!se+!s]'!%\k$!%3A+<hQ34!yR$!s?$!s|%iO<!v>a!$FJ$!v>Fe!v>'S<jO!#Ko$mQ1h!{l&30g02<9S<kQ1gf0O2S<!+dG%<lQ!%7m$8ZO2S<m!{P$+01df1g02<cS<n!sj+Q!se%!ud$oO2S<p!sh$oQ<mO2S<q!{v&!s<'9!,\s$<rg02=JS<sQ<pQ<q!sG,!tG%1of0!zM$3Q3~O1S<tO2S<uO2g02>3S<vQ<pO1Q<f!#6;%2;!sY/!s4$!ww$vQ2;f1f0O2O1i2r1y!sH$r!sN%S<w!tw$o!we&!u6%xQ<mQ<ug02>QS<yQ!#7J-!s%&<!t;/!s1:<!th'!&{\$2?!%|}$!s1$ZQ1<!td&4O2i2s1m!s]$si2t1!#9&$tS<!+UB$0!yR'0O2Q8ZQ<tg02@>S<{!zS&!s%%8YQ8Y!tZ:;h!sj&8Yf0O!'@/&3S<|!z\&<iO<OBO<O6f0O4Q!wc$@cS<}Q!'<_&<~Q:o!#8@&AO2S=!$%Y%Q46!#:60S=1Q<}!'4#+=2Q5YQ!sU+1O!sU33Q!'-B%@O2S=4Q!',z'1@O2Q4P!sT15!',&%!',R$!+Ro$!',R$!uK$5S=6!sH&=!#;]-5S=7!t6&7aO2S=8!t6,7!#gI%2:!#lA3S=9!t>07a!t>5:!'-d/!$$415S=;Q5IQ5LQ5PQ5Q!v9$!'=F'=<Q:c!v:-{!tL3=Q<}!':q'=>!sN'_O2!s\-`!s\3?!wG%!'5?%=@Q5T!sU-B!sU3AQ5SQ5W!wM'~O2S=BQ5JQ5U!v5&!$/L/!sZ$C!wM1~!v55D!v50!$0615S=E!t>&4?O2S=F!wU,4?!wU,<O2S=G!tI1H!tI04?!tI5I!wX1<!tI3JQ5XQ5\Q5]Q5`!}]'!#771!%a\-!#wXP!$/8B!&tOLQQ6IQ::!$5K4:!$sXH!%b4&!#7Q$97!%;$$;f1Q:!%Mn,f1!%:|$;f2Q91!#`r7?f!#85&EO2S=Kp,1SfC!#Me&i2u!'3R$8!&a>$ui2v!s7%9!#9u$vi2w!s7&!%6Z$wi2x!s7&!%c:$xi2y!s7&!s{%yi2z!s7&!#:V$zi2{!s7&!&`K${i2|!s7&!%7B$|i2}!s7&!%;1$}i2~!s7&!&`:$~i30!s7&!tx$30i318!s7$10!ty$31i32!s8'!tz$32i33!s8'!t{$33i34!s8'!t|$34i35!s8'!t}$35i36!s8'!t~$36i37!s8'!u#$37i383Hx!tG%8O2i392HxpB0139!#7H$O8O4!#VQ0<L!#E4=<KO1Q!#Eu/e!#Gq18KO4!#HA3<0!#HA<<0O3S=L!#HA'=L!#HA4<1!#HA$3Q5N!#Q]4<S!#HC+25O2S=M!u33!#H>&Q!#H9$25!#H9&=N!#H9;cQ<R!{$%!sv5?!%5s+Q2x!#H8&=O!#H8,!#~q6!$,_0!'5_'61Q9NO3S=!%hs'=Q!sS37FQ!%i:+=R!sE&!s/,Q!s/4!sJ=!tP,1!$-~,=S!s`=S!s/4!sJ=!$07+!':S'oQ=PO!$UM'=T!sk=T!t7N!uaG!t:B!$;08!s$S!#Wso!$}Of!#X_D!%ewD!%e<[!&Xf@!%e<G8oQ<T!%d=~!%d=-:1Q;9Q;:Q;=Q9gQ!%aq$!%b@1;O2S=U!$1,$!#:w';>!sG+!#V},!#?1-!s+D!#YDI!%aJ8!${'bQ:FQ=MQ=O!#SXl9I!#P@B=M!#SX0Q!#SS+!#[Q%xQ;@Q<V!tc&<cQ!#SK,2x!#SK0!#8=$VQ!#SF3Q!#SA5<hQ2xQ25!&17&!sb$W!#S1h!uoFV!#S1'=X!#S13!ur%!#R|/!s9%8Y!-'B$=YO2S=Z!#S-,Q!#S%&!sb&oO2S=[!#RB%=ZO2S=\!#:^%!s<'<QO2O2S=]Q<sQ=[Q=\!sB,!t?'!#RC-5O1S=^O2S=_O2Q<vQ=[!#Rq?!#RL'<xQ=ZQ=_Q!#R<^<!,#[$!y,&b!#>4&O2Q=YQ=^Q!#QVM<|!xi&=W!#Q>/=]Q<~Q=1Q=2Q=3Q=4Q=5Q=6Q=7Q=8Q=9Q=:Q!#Mu1=<Q==Q=>Q=?Q=@Q!#LJ'=BQ=CQ=DQ=EQ=FQ=HQ=IQ!#J#0!#4-8!#>W4!&%-';5!&#e$=`!#<&'a!sS3!#?+';6!sS&b!sS+c!#;1&!s/+a!s/4!sJj!#?:-!t^&S!$lc$=d!t^+e!s\'e!t^~!t^%!t:]!#>Rq!$nr$!&x+$!$nf&!#O_v7N!#O_S!#nh$7NQ9I!$]H+!$TM~!$TMN!&v#[!%huI!sS&|!unL!$UhD!$UID!$U&,!%hT+!#@o_B!#@uJ!#TT&f4!#TS+1<f4Q2!+/&&!$UA'!%3d'8Q!%=p,8Q!%=f$Q28Q78!%=Y&78!%=Y$8Q9ff!-b8'f8!$V$$;f9Q7:O!&oRX!#AS<!':s8!$U{&!#9+&!#A^$Q!#VK&!#A^N!$KU-!wX%!$c&$w!s+$x!s+$y!s+$z!s+${!s+$!$9\$}!s+$~pB21!'d:$!'d/$3!#U1%!s+$!#Tq%!s+$!#TY%p!#TR%p!#TL4!#uo4<Z!#QN<Q<YO1Q!#R7/!#TS2;|!#TS62!#TS=2O3S=f!#TS+f!#TS53e!$Nu3g02AT!sx/2YQ:\!s{%O2S=gQ;sQ2YQ=gQ;v!s/'x!s/'z!s/'}!s/&<0!s/'2Q2ZQ=!%d^3S=hO4S=ieQ=iQ7fQ:\!s%$]Q1oO2S=jQ;hO2S=kQ=kQ:\Q!s7$p-0f0!sM+p-0f1g02B]S=l!++x%:_Q1hQ;h!%h|+!$GM$F!$GMgA!$GM>f1O2!#mr$f!#l8$3:1si3;1kn200112r00012113:13;i3<1a!s?%3<!s?&2r12t!yk$<S=mQ:_!ul%Q:_!ug%!$HC$O4Q34O4S=n!w$$k!sN7<Q2:O4!%ka+S=o!sS=7Q4D!s{+p!sN=C!s{%!sN%q!sN&!s/+!sW6I!tT4r!sS<:W!sS&xO4S=s!yJ$kO1S=tO3S=uO3S=vO3S=wO3S=xO3S=yO3S=zg02CbS={!xn%!%\+&!&o/%8Zp+02D!#oW&ZO2S=|!#Kt%!#Kz%j!~a$mi3=4accq!~9$=S=}!sL0!#|xA!#>AU!%;}$!$Gp'!$,}F<9Q:9!$,}$:}!#;Q+!#:$?!#9A+!&ZQ%44O2S=!'|+%1<Q=~!$8}$;!#fj&!%uP%2s1!%uQ0!v7%O:Q!|yDA!|yh<!$QH?>0!$G/$>1!&ls-O2S>2eQ!s&'7f!z_$mQ=oQ=y!$Eo/!u;7!&Pc$!zj'!#bA&S>3Q!yt'Q1GQ1H!tu$!&w#&Y!sX+1S>4p+02G!z+&>!t]$5!y^0!#Qtft!#QtB!#Sz,!$#b'!#Tw0S>!#:g$=!te&!%9EL!%;gL!%9o-!|S+!#M_>p!#M_,!s8%!%a$$wO2!s7&9x!'uB$>7!y%&5vO2!sn3!%:,';6!sn'y!'FJ0Q!$l`6!%9k/9f2!#Iw+f1Q7IO!'B[~!'B[$IO2S>8!~nH>8Q!'BX~!'BX4!$;,$!tv%!'r{%2S>9Q6R!&;4/!'pA'QO3S>:Q>8!'p6L!v__X!#6DHX!vT~!vT6>9!'E{/6X!v'8!ulWo!$Z:,QQ6nO3S>;!#9@M>;Q9t!$@?%!&@61HO2!#Pn,S><!#L``Q!~S26w!'>E'Q6!,T<$4Q1Af3O2S>=!'bs-Q!'>p3!sP%4O2S>>!'>z/!#f|'4!'%>$>?!$@{$!s3%@!#;2'>@!&0P0>?!uf%!&60U!#LI$f0f4f;p,1Sf5f<f3f:f2fAO9!#;~2!%:g/!%9/qp!#=-&!$UZ&!#=6=>0Q8<O!&1/4O2S>AeQ!s&'!#;~+pQ=xQ!#B:4E!#B:-=|Q!#Ad~!#Ad,!$bl2DO2O3S>B!{`OB!#AzfDO2S>C!yn,C!#Azj>1!&k?-O2S>DeQ!s&'!w],qQ=w!$Ee/!#@];!sm%!#@X$!x7-!',#&!x6,H!x6k96Q:;!vqJ98Q:=!vP/!&;v2!{C,!$%'%!{CBC!{C,!v_'EeQ!s&&S>F!vb1vQ!s80rQ=u!$Wj+!#C}41|!#C}'!#Cp&>5Q>6!#AuN!'d{~!'d{m!%V4EQ!#8$1!#C^:!+8Q+o!#hD3TQ!#CQ&!#hE&>G!#DF3!$$$'!%V]'oO3S>H!#Cv25p!#Cm'!st+I!st&!s/,G!s/4!sJ~!sJ~!sJZ!#jOw!%ZI02!s628!&nd%7O2S>JO4!+;q$!s_-7Kf4!#H=,3!%[A4!sf$8O2O4S>KO!'d8~!'d8&CO2S>L!#H[H!'d5~!'d5<]O2S>M!#E8+>:Q>L!#H=~!#H=+!tO%6O2S>N!vAIN!#HH~!#HHC>N!v6O!+<X[>8!'6>$>O!vD-5O2S>P!#@0NP!&8E$>QQ6EQ!#Ow'O7S>R!u2w!t6&!#\wN>9!'=&$>S!sa$P!tq-T!tqxO!tqN!tc&!vV/U!tcx!}2/9Q7R!yz+!s^QU!#wu6!#N5+!#sweji3>4__x7pB013>i3?4__x8!s4$!'+Y'!#=]4!$5K$;f7!+]1&!#NL'7Q1<Q>=f9!#NB,5?!#Nl1>>f:!sF-!&4'%h!&2w$9Q79!&$a%>V!&sp&^f7!sB%=U!t%$2S>W!sB'_!s^+:!sB'X!#uR+<Q1<f9!&&80!s:'!'gQ-9Q7;Q!'f+$9Q1<Q7`!#Ow07;!#OwF!#uZZjpB113!sJ$3?f0fL!'es7MfTf3fR!'eyA!%A{0!s+$!%d[~!%d[~!%d[V!&\`+!#J/AI!#RL9YeQ!s&'!#Iw+sQ=t!$K91!#gN<x!#Mo<!$:{'=Y!#Mq$!#g7$=YO2!#Mp%=!v_%m!#Gq5!&mk~!&mkY!&l4D!&k_C!#]B&!$u~&!&kj,!#58Z!vT0:1Q:2Q:4Q!&j6$:6Q29Q<U!&j-YQ!&iU0O:!#}m2!z4A:W!z4-!y>$S>ZeQ!s&':A!z/%!&c%2g02DmS>[!t%&>!#|/$kQ=nQ=zO3S>\O3S>]eQ>]Q2bQ64!#uw$>^Q>\!'J~$>^g02F3S>_Q2Cg02G:S>`Q7yQ2cQ2YQ2WQ2\!s/-ZQ2W!#J'$S>aQ2YQ1jQ:]O1g02HRS>bQ8<O1!s>-Q>b!'L$'1S>c!sA3C!sT5F!s92cQ2Z!s4'!#KN-S>dg02IWS>eQ2MQ:`Q;lg02JcS>fQ!#sRc=!#sR1O2Q=hO5O7Q!vr%gdQ>gg02KCp,2fxQ2CQ!vV%>aQ>d!t\%Q=hp+02C!tYb>!tY2S>hQ7l!#u-$Q2M!/ei%2MQ!/oO%gQ2MO2dO3S>ip+02BQ2Og02LN!wP$PO1S>jQ2YQ:]Q7r!$G_%!s4+!#tH&!s9-o!s40w!s40x!s4/3!s^032!s403!s404!s4+87!s/'!'p3%!s4$g02MWQ:Z!+aZ$>k!sJ'I!s/&:Y!s8'C!s|,7t!s|+:Z!s=-v!tI/7!u7,:W!s/'X!sF-z!sT0{!s40|!s40}!s40~!s4/80!s40!v708!v708!v7084!s405O1Q2Z!{a%3!s$aS>lQ2Yg02N_S>mg02OeS>n!%KQ&x!&c;'>mQ>n!'sh'g02PkQ8FQ>kO2!%Qw$>m!~_'oQ2mQ8E!u$%!%TA11!0%XU!s%~Q1WO1!s$~1S>pO1S>q!%UR58Q!s=-!%Vv7!s]8;!s=9AQ1X!s=6B!sT9E!s=82n!wf&>p!u2%r!sJ6!#c>&!sB7o!s=9w!s=9x!s=83!t&932!s=93!s=94!s=85f!s=9g!s=9h!s=9i!s=87B!s=9s!s=9t!s=9u!s=9v!s=9!vw97!vw97y!s=9z!s=9{!s=9|!s=9}!s=9~!s=880!s=9!xh98!xh98!xh98!xh985!s=%!%_H4!s$c!t8$qQ;r!s/'u!s/&8K!s/'J!sA'|!sA3;|Q2ZQ;q!#69&s!s~1!$A'$;qO2S>t!uC$q!sw&8KO!#6t$!0/b$>s!sU&=kQ:]O2S>uQ:_!s4%Q=r!+&|+Q2YQ!sB0qQ8F!s=6pQ8C!s=6o!sp>nQ8<!tc&u!#:6/9S>vQ:D!#Ec%2b!%f5$R3S>wQ64!'$N$2S>xQ:_Q!s9,Q!s[$O4S>y!#Ei%xg02S<!#B1+2c!#B4%!#Cp,Q!#Ck$>h!#Bw%S>zQ!'%Z&8Q>yO3dQ2dg02T=S>{Q1ff0O1Q1f!'{h$!&yR$ff2O1f1f0!'E@'<kf3f2O2!s/%!'l/$>|!#W6%!sI+!&S5$!s/$0!#V='ff3O1!sA$!+ci&>}Q>|!sB&4O1!t$$!sB&g02T[f2!tJ%f0n20!$GT&12!s-%0i3@2b!$Ie$@i3A2b1!s2$!#ZD$tS>~Q!uM4>}pB113@!s+$!#VE$tS?0f0Q1gQ2NQ1vQ2MO1S?!%86&2M!'m{'<k!sK%!uO$Q1gQ?!ut$d!$bi%if6f5f4f3f2Q8VQ>^Q>\!s+$!#KA&!$<v$D!$<vg?!$<v??2f0O3i3B1l!v0$Bf1Q>_!yD7zO7f0O6ON!,O4,8g02U?S?3Q?2g02VDQ>vO1S?4!xt$28Q2V!$ML%!0'f$2WHg02XPQ:`g02YXO2Q?!%^E%\O3S?5!v^$hQ1q!y,%S?6!',F%Ff!,M|3!tM%Z[S?7!$Ld%CQ?2Q>vO4!,Pj:DQ!#I;$C!,Pj%!s@%f0!'%J%!u;$[_!u;&8O2O1g02\aS?9Q?2!s_$g02]h!sG&:O!,U|$!-`9&!yc$!uC$!v?,Q?3!x<&E!x<h@!x<A;Q!wB0!vo+!vf+G!vf8Q!va+DQ?;!va@E!,TM%D!va:;Q!vW%Q?9Q?;!sy&!vH9!,UmO!-\8%2!-\8$S?<!,UpME!tU$!xg%!,Up9!-\;J2Bp+02A!wQ$!,UpBI!{%%=!w51!ux-!-b&1!yF1G!yFhB!yFA>!yF=!u-3!y=0FQ?>!y=5?<!x~5>!x~/>!sb&!x~3!uo0H!uohC!uoA?Q?4f1!uo5!x'+J!|7BGQ??!|7@H!zo&G!|711!v7'?!v7/?!sy&!v71!|/P!-`M%2!-`M$S?@!|/NI!u#$!tR%!|/:!-`PJ2Fp!}$+!|/CM!|/%A!|/J!y8+J!y8hE!%}R??4f3!y551qf6f1O2Q!u'3!y20J!tv&K!tvhF!{0AB!}>6@!z,+4!z,'B!z,/B!tt%!z,4!uc4!%>c$!wt%N!{xBK!ul&L!ulhG!ulAC!}2@L!{r&K!}215!v''C!v'/!u3&!v'0!}0PO!t<&N!}0&D!}0NM!t}$!tP%!}0:J!}0KJp!~%+!}0CQf!,i'M!y%19!y%-P!y%BN!y%&O!y%hJ!y%AE!{o6D!xj+8!xj'E!xj/E!tt%!xj2!u8-O!u8&P!u8hK!u8AF!{;@!-ar%2O!{;19!uO'F!uO/F!sP%!uO-!{9PS!t:&R!{9&G!{9NQ!t{$!tN%!{9:N!{9K!tS$!|2%!{9CU!{9N!xM+Q!xM&R!xMhM!#9H?!z\5!w9+f<Q!'P|-S!t\hN!z'AH!yE/H!u{%!yE0!y09!-^k%2!-^k$S?I!u:+=Q1v!#ox$?Jg02^kS?KQ?K!sS%1vQ9nO1S?Lg02_mS?MQ!-tH$26Q24!yC&!'Kh$?O2S?!&?o&3Q1vQ<WO1S?OQ?MQ2x!up&O2S?P!t|+S?Q!%52+!w%/!tm2!w%+T!w%hO!w%ARQ>j!w%+R!v#%>o!w%DU!w%&T!w%&S!u:+>Q?JQ!vt+TQ?LQ!vg5PQ!v\'S?TO3Q?OQ!vH-!|-%ef0O1Q?QQ!'sK%n!v&$!t]9V!t]&U!t]&U!t]+?!t]0U!$&y&!ta5Q!ta-V!ta6012kf0Q30!%R8%!x0/!ut=<`Q!uW6!uI&<W!uI>W!uI&V!#6I0@!t/0V!t/$!uB4RQ!z[0!uh%!uC5!y_%!%#1/!uL/!vc=<`Q!vB$!%Qk+!uS/>~Q!#\r'QQ?J!#\j&P!#\j2Q!#\j+J!#\j/!#=`&!#{-$P!#{-,!0m{$Q?JO!+KU$hQ?JQ1h!vc;Y!vc&X!y-&W!uI+Bf0!uH,X!ve9T!ve&S?XO2S?YO3S?Z!uk2S?!-X|$O4i3C1bpB013Cf1Q2Qf0!vo2!tf-!-b\%2W!xK1A!vO$!td'W!td9S!xK1!wH6g02`jS?\!#<:L[!t^&Z!t^&!#<7KY!uD$!t|%!#<79V!#<7JV!ys$!w?$!#<7B]!#<7HfBQ?\!usDZ!us&Y!wS1CQ!0hK'!v+K!v#%!uB$!v+;U!v+K!v#%p+02S!v+'!#F^'CQ2TO2S?]Q!0hJ'!vF01qfE!#G%,!0JIAQ?[Q:F!~Z1!|7-!zR$[!u~JQ?[!uz,!u=$!v#;T!#6k&^!v&E!u}%p+02RO7S?_O=S?`!v00BQ!0kQ1?a!v03D!v0-[!v05S?bO2S?cO2f0Q:FQ?`Q?cg02aD!uM$Z!uM3?^p,2btQ?_!t|,pbQ?Pg02bgQ1!xz$X!s\3!0[V&?_Q?^Q30Q?!|P$!~N$3Q9?g02dKQ?XQ?^Q4GQ?!+p\$!-5k+7<Q2:O3S?dO1S?e!s<&!~}/U!#4c'!/w_$4Q7<Q1=Q?f!%VO%Q4K!s3,!uz'Q4N!s;'Q=G!xT$!%oA$K!t'0V!t'+g!%oQ$?!-/^%?h!%WU/Q4RQ!sI&Q2;!u+&2S?!+;M&7<!t$3W!t$+j!t$&k!$Gi$?k!$;,$!t$+VQ!sI&Q?d!uv'=!sr0X!sr+!+;_$Q!-&2+Q4YQ!s<'!se+!tY2Y!se+m!sO&m!se+1=Q!s<'!s_5Z!s_&!sF,!#]A;!-ai%!t-&!x6/!sS6\!|9'n!x@1n!x@/n!x@7n!x@<!t56!0<|%S?o!wH&p!xJ&p!xJ5!sI%Q!x?6!t#6^!t#'!&Gg%?r!xI&r!xI5q!xI9!s|6!-]h%S?s!xS8s!xS9!so6`!so't!sY&t!x]0t!x]3!si6a!x=/1o!,QG~!,QG~!,QGZf]Q2bQ59Q!-3,$!zT&=GeS?uO!'l@&2:fX!yg$f!#5'$O2feQ!sF1!&iY$f`!sh'!$ls@!#M1$5bg02eaS?v!$kj%7FQ=`O3Q!s7+!$m47;T!#L}%5cQ9RQ5v!xs'!,~>&!se,1Q!%XQ$!&wW0!+[o$>rO2!+>^%!$m`0>HQ=d!t1'!t'$S?x!t%'!s/+w!s/4!sJ~!$k`J!$k@8!+Zp39O2f9!$jr,9Q>J!-$B$!$k8&!sD-!$kW-9f3Q!$k%_!+ZjIq!$g1c!,~OVqQ!,~J1?y!$k:IPQ!$d+-9HO3S?z!%4_%9!%YT&6G!$ft&JO2S?{!wy'!%561q!sL'TO2O3!+e}$!$k|a8o!u6BU!w<i!vNW!vF0G!v0%!s6$?{!';S0!1G=&!vU<>LO3Q6U!vMN!$jQD!$i$D!$ge-!w&CN!%_{+!$f=lpB013!sJ$3?i3D4__x9!s4$DQ!#6}>!+ZX+!#7X%?dQ!,rB'?|!#@e+!%[`$2O2!#<&'f8!$es$!$dD$24Q7<f:!+F5$!#<m'!#8g'!s_$;f!%uj&Q!t%1Q1<f6!'$<-!&Wi%4f9!#Bp&!t1+;O2f4!t1->VQ>WQ>X!sv%f7!&c?$1!$Z]-!s+A!$ehO!s+$Df0f]fd!#>{&3!1'{$!$es'\fcf3fbf2fi!$es7!$emNi3E3H!%[v%Ei3F3H!%[e%Fi3G2r!%[w$Gi3H2q!s2%Hi3I3H3!&33$Ii3J3H38!s3$Ji3K3H!%\F%K!sk'L3H!%\e%Li3M2r!%\w$Mi3N2q!s2%Ni3O3H!%]8%Oi3P3H!%]K%Pi3Q3H!%]^%Q!tr'R3H!%]}%!$gQ$!$g{~!$g{~!$g{83O?!#OQ$!#@i'!%4l>!~iF!+kP+!%4zB!{G%!,'7%!%8M'pb!+L,12bQ8aQ?PO2O?Q:FQ?aQ?bg02fM!#Sq'!+@e$2S!#_~&eQ2S!#_~$2VeS?}O2S?~!#iA/Y!#iAgT!#iA>g02fkQ>lQ?!/p9$1!#Uc&f>Q?}O!$@P$h!#Ux'2S@0O6!#Ut%!t|%!#Y?%!#b5$!s6&!s1$pQ1h!$2L$!sI%!#`s$Q@0Q?]f0O6i3S1ApB213S!#Vs$f<f1g02gof1Q2[!s%$df0O5O2i3T3Hr0!sh$T!wb$0!%cd+i3U3Hms!sp$!{#%i!s2,3Ui3V4__r!z9$3V!si$Ui3W4Hinv!s4$W!&Mx$n211100001012!s/$0!#n6$ii3X3Hfr!sS$X!sSEY2HR!sR$Y!sRC!s+$2!sL'0!sL-123000i3Z1!|%$3Zi3[5Hacc!u]%[i3\4Hac!uK%\i3]4Hsok!s4$]i3^3Hf!}#$3^i3_3Hv!s3%_i3`5Hpin!sk%`i3a4Hsc!#3=$ai3b3Hs!sx%bi3c4Hpb!sO%ci3d4Hts!}J$3di3e3_H!$zQ$ei3f3C8!$zP$f!u@+0!v:;g3_H6!sS$g!um7!sS1h3_H5!sS$h!sSEi3_H4!sS$i!sSEj3_H!zN%j!sSEk3_H!$J?$k!sSEl3_H!$J`$l!sSEm3C3!t$%m!sSEn3C2!uW%n!zBEo3_H!|=%o!t$Ep2_H!sR$p!sR?213<i3q2Fs!sR$qi3r4_H1!t4%r!xiEs2Cn!sR$s!u5+!sR<t3_H!#B#$t!ubEu3_H!z?%u!ubC!sL$e!sLHg!tGCp!zWHp!zP0!sr@j!sLHk!t@Hl!sLHo!t@H!y+>i3v3HM'!y3$vi3w5HSVin!s5$wi3x4AmS!sC%xi3y3AmS!s3$yi3z2M!y]%zi3{2MF!s2${!y[E|2MS!sR$|!sR?213<!uW%!u72!s~<}3Sh!t#%}!vX?!{j%~3Hn!&N=$~i402HrpB0140i412Hu!s2$1i422HM!s2$2i433H16!s3$3i443H1!~S$44i453H13!s3$5i463H2!t`$46i473H1!{i$47i482!{u%48i494fill!s4$9i4:3low!s3$:i4;4used!s4$;i4<2tb!s2$<i4=2wk!s2$=i4>3cnt!s3$!#LL$si4?4reg!wW$4?i4@4FpIspB214@i4A3FpI!s3$Ai4B4Fps1!s4$Bi4C4FpF!sO%Ci4D3FpF!s3$Di4E4FpS!sA%Ei4F3Fp!xj$4Fo").
Qed.
End Walk.
End FXG.

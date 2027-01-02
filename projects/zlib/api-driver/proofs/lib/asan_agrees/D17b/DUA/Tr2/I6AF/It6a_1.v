(*                             speed edition (proof only, statements SAME): blk_CLT's two-run sentence split by a text-local symexF_open (E1/SymEx2F.symexF word for word with its six assertions left open, closed one per sentence), plus a text-local #[local] symexF_acc_hook0 fast path for the access goals; c12 worst sentence 1.05 s u, was 6.0 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's count loop (+0x15c .. +0x1e0,            ), on the body
   memory ITMEM (ItMemA): count[len]++ per symbol. Both shadow checks per trip are over shz0 ranges (lens in the
   state block, count in the frame), so each read is RVal (ELit 0) closed by sh_rd. The kept registers of the body
   are [KCb]. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_It6a_1 () := KReplay.lz_vm "#$M3C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr24I6AF5ItFpA4fi_SC9!svULibA5ExecF3rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!v=n5fi_SsC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!x5rF!unrFs!swrs1!uhrI!v}=sub!u4rIsI!{K?0I45stdpp9bitvector;definitions2bv00!|4>N02!t,,4Init9Datatypes6option00C:!uHT8ZlibSpec6zmodel6ZIface3arr!t><4list00!sF=prod!sF>3nat00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapC=!wqf6It6a_13FXG3KC!xmi6ItMemA5ITMEM!ug25Logic3and00!zG<2le!#5r?1!s`>t!t?82eq00C8!xxUPropExec4getrK!zlD!#6j,!tL-4True01C!se@4BvWf!#9KU2E1:SymEx2Expr2zw!~>=mul!xOo8ITM_lens!u+Y6MemRel5cell!#64c3D6A6Segs6a8s6a_segsK!|z@2!sEA1!#3>l7arr_get!wBo6ITM_shC;!sya7ShadowA4shz0!|H:x00I!#@z_7mstepsF!}8bmkst!y=n7s6a_rom!#7X<bool!#4T=3eqb!uGV7CatExec6wbytes!#8@:?!s<26BvBase=Z_to_le_!sc%!}/X9!#35$Tac6reg_inK!#:s@2!sFB1K!vaA2!{_o7ITM_map!#3z_6mapped!sj`9!s7$_ou!~6p3ITWC!#;y7notK!#@{B2!#4cqlen!vB`4cell!shZSymAux6fcellsK!#=k:!#>I<>pow_pos_nonnegI!#=/<!~A=:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!#3~;:comparison!ti>7!sL%eI!tf5:ZM!s1';!s\%!w<$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#9q<uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#9n=!v>$!t8J!uyG6!t\E3!smF3!x_<8B!sJ&!sH6!{l-CZ!sT$Checker_sound!#<LA1!sxA=!sx0!sR6!{d&4f!zO5!#6e%or00!#E?j3SHB!#5&;8eqb_spec!|#<7reflect!#Um-5Lists7ListDef6Forall02I!#9m[Ex28sidecond00C!snac_denot!#C0b3mkEC!v4;3app!#D9cNoVal!#E$c2F0!uadF0'K!x'i5K!#SVb4expr0:!snj2!snj1!v>j1K!#\^?5Instr;branch_!sX$!u8k3!snj9!snj;!#\_?3!#Q-f9!#5Y$Sym6sh0_rd!#9jD7K!#8&?!#Aj/3!#;TC!#Bg%4!tF>3Pol!#<FE!sp&5!sOK7!uaE4!#=cH!#?gE5!#Vd^3rdn!#_kded!#NiC1!#UORbytes_le_to_Z!#P178eq_ind_r!#Nr_;u16_read_at!#KD<add_0_r!sG<9mod_small!#=?B1!#<O_9scs!#<Ph=!t^%_of_rev!#Q#73and!t~[!t7,7pins_okI!#4hh0!#DN<pro!t~\!{5/vv!ujc8vb_go!#?Fe8f!soj7rg!so$!#DU_6region00K!slg1!#VbBdiv!#VbI7div_mo!#|V<=mod_pos_boun!sMBneg!sM25!tj$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#MdE7!#KU75False!#Hfa7flat_ok!#Gy<snd!t0`6sok!t/@fst!#8QJ>Riscv!sE+8store_ok!#\Q<to_na!#5ic>symex_!t=+!wy5;ZifyClasses;rew_iff_rev!x$3Peano2le!#Xa7!sk/5mkrel!uO=of!uO$!sF24Znat5Nat2Z6inj_le!#vj@;bv_unsigned!t_B7!uL&!sMB9and_morph!sOB6eq!su%!#=W6!v\%fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!wXE!#Pme8!#6m%!#7^V!#sQ,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs_ok!sla8run_accs!$'Yr4itC!#@>c4RVal!skc;entry_state!#5j;6length!vka<symexF!#^z%!#7i^9sym!u$%01!#>e`s!ut$!#>eb!sl&!tZa!uK-!#<1`3run!$7C=N00!#7&@5bv_eq!#=\`reg!}4]!vu+_reg!#D~dchang!#yJZ!sn-sr_pi!$/z[!sn%5sr_i!#@Nainv!vyc4s_pc!sh`9mem!#OE^!v-+_log!#<b76!#S;$!#yW9x01C3!{+%7tactics<f_equal_hel!$<2s9KCb_frame!#U8;tra!y4b6s!$3U$!zhb:!$+k$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition IT_CL0 : Z := (addr! (AddrA.f_inflate_table + 0x15c)).    (* count loop entry: codes = 0? *)
Definition IT_CLH : Z := (addr! (AddrA.f_inflate_table + 0x170)).    (* count loop head *)
Definition IT_CLX : Z := (addr! (AddrA.f_inflate_table + 0x1e0)).    (* after the loop: *bits *)
Definition itC1 : cfg := CFG [] [] [EVar 1%nat] [IT_CLH; IT_CLX] [].

(** the body's kept registers: sp, s1, s3 = pb, s4 = SHB, s5 = work, s6 = lens + 2 lo, s7 = count, s8 = type, s9 = codes *)
Definition KCb (spb s1 pb S lo codes F cty : Z) (regs : bvmap 5 word) : Prop :=
  getr regs 2 = zw spb /\ getr regs 9 = zw s1 /\ getr regs 19 = zw pb /\ getr regs 20 = zw SHB
  /\ getr regs 21 = zw (S + 808) /\ getr regs 22 = zw (S + 168 + 2 * lo) /\ getr regs 23 = zw (F + 32)
  /\ getr regs 24 = zw cty /\ getr regs 25 = zw codes /\ getr regs 27 = zw F.
Definition kcb_list : list reg := [2; 9; 19; 20; 21; 22; 23; 24; 25; 27]%bv.
Definition kcb_kept (L : list reg) : bool := forallb (fun k => negb (reg_in k L)) kcb_list.

Lemma KCb_frame : forall spb s1 pb S lo codes F cty regs R L,
  kcb_kept L = true -> KCb spb s1 pb S lo codes F cty regs ->
  (forall r : reg, reg_in r L = false -> getr R r = getr regs r) -> KCb spb s1 pb S lo codes F cty R.
Proof.
  intros spb s1 pb S lo codes F cty regs R L HL HK Hfr.
  unfold kcb_kept, kcb_list in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KCb in *.
  repeat match goal with |- _ /\ _ => split end;
  match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto.
Qed.

(** the model's counts stay below the number of symbols seen *)
Lemma itm_count_n_bound : forall n lens lo j, Z.of_nat n < 65536 ->
  0 <= arr_get (itm_count_k lens lo (Z.of_nat n)) j <= Z.of_nat n.
Proof.
  induction n as [|n IH]; intros lens lo j Hn.
  - rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, itm_count_k_step by lia. cbv zeta. rewrite arr_get_set.
    destruct (_ && _); [| specialize (IH lens lo j ltac:(lia)); lia].
    pose proof (IH lens lo (arr_get lens (lo + Z.of_nat n)) ltac:(lia)). rewrite wrap16_id by lia. lia.
Qed.
Lemma itm_count_k_bound : forall lens lo k, 0 <= k < 65536 -> forall j, 0 <= arr_get (itm_count_k lens lo k) j <= k.
Proof. intros lens lo k Hk j. pose proof (itm_count_n_bound (Z.to_nat k) lens lo j ltac:(lia)) as H. rewrite Z2Nat.id in H by lia. exact H. Qed.

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B. Let Hl15 := ib_l15 _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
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
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | idtac]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac kcb_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).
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
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.

(* the frame slots s1 + 8 .. s1 + 120 *)
Definition SVin (SV : list (Z * nat * Z)) : Prop :=
  forall e, In e SV -> let '(o, w, _) := e in 8 <= o /\ o + Z.of_nat w <= 120.

(** CLT: one trip of the count loop, +0x170 -> +0x170 / +0x1e0 *)
Lemma blk_CLT : forall i m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= i < codes ->
  getr regs 10 = zw (S + 168 + (lo + i) * 2) -> getr regs 13 = zw (S + 168 + (lo + i) * 2) -> getr regs 12 = zw (codes - i) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs (((waddr! (AddrA.f_inflate_table + 0x170)) : word)) m s6a_rom)
                               (mkst R (if codes - i =? 1 then ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) else ((waddr! (AddrA.f_inflate_table + 0x170)) : word)) m' s6a_rom)
   /\ m' = wbytes m (zw (F + 32 + 2 * arr_get lens (lo + i)))
                    (Z_to_le_bytes 2 (arr_get cnt (arr_get lens (lo + i)) + 1))
   /\ KC R /\ getr R 10 = zw (S + 168 + (lo + (i + 1)) * 2) /\ getr R 13 = zw (S + 168 + (lo + (i + 1)) * 2)
   /\ getr R 12 = zw (codes - (i + 1))
   /\ (forall r, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_It6a_1 ()) [] "#6;3p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3p'4g0000p,3RNGp,1Sp,1Fp,2s1p,3FPIO5g001@S1!sI-g002BS11g002`S12Q!s%$g003ES13Q!s7'!s%-3Q13g003jS14O1O1S15O1S16O1!s$%S17!s,%8!s8,9O3g004O!ti>Q!td'g005`S1:g006=S1;!tt&6ZS1<Q11!tR$!tG&=!s6$3!s6+>O2S1?O2S1@!sP'!s%M3!s%I!uc$A!t>%B!uX'!s$KS1C!s,%DO2S1E!ts$8O1S1F!v?$77!v?Gp,1F!uU7!wt%!v%&GO1S1HO1S1I!tI'JO1S1K!t7$8G!t7GQ1:Q!wF$FQ!vt%LQ!u/%M!tM$IO1S1N!sv$9X!u/I2s1!sa$7O1S1O!sa$:i!tYI!x=S!v%,PO1S1QO1S1RO1S1SO1S1T!v3'U!we1VO1S1WO1S1Xg00<9S1Y!tIO3!s+'3!s2'!s>+!t[&ZO1S1[O1S1\O1!s$GQ1XO2!vH$<V!w{M!y6=2!th4!s+%!vD$]O1S1^!t]?S1_!x{&`!x{$!t7-3Q!z4%aO1S1b!sU$3g00=gS1cg00>ES1dg00>hS1eQ1TO1S1fO1S1gg00?FS1hQ1dQ1eQ1Q!t7%iO1S1jpB1000S1kg00?hS1lQ!s%&cQ!s}$A6S1mg00AVS1nQ1n!s<%B6S1oO2Q1cO2O1g00BU!t%$!to$pQ1gO2S1qg00CAS1rp,3spb!vn&2pb!w$%2lop,5codes!w5%3ctyf0O9g00DUS1sp,2M0!sR&!s[$F!{H,!y_$tf8f7f6f5f4f3f2O=g00EgS1ug00FBS1vg00F^S1wf:O2S1xg00G<S1yf:!tG'O2O2g00GXS1zQ!vH$H2S1{f3g00I3S1|Q1p!t>$!~I$}g00IVS1~g00J2S20!sD$}O2dO3S21!sq$JUS22!y;$:p,1S!y?13!so%23!x]+24O2S25g00KYS26!s\$2lof;O2Q1=O2O2O1O3Q!tl$Q1{f4Q!tb,3Q!{U$27O1S28Q1~Q!t`%28!t`&9O2Q!t[%25Q!t'-<!t':5!t'-[O1S2:!s{-:!s{&;!s{&Y!vb'f=!sn%g00L6!wz/!xN/!x//p,4lensp,1BQ1tf=f<f;f:f9!x<$4OBg00MKS2<g00NNS2=f=Q25Q1=g00ObS2>Q2>g00PAS2?!vb%!#:+'J!s6%Ag00P`S2BQ1c!t;&O2S2CO7g00R2!trV>!tt05OBQ!y{$SES2DQ2=f>!xZ%9O4Q1uQ!s:&!xq%!#9B$SO1S2EO2S2FQ2EO4!sJ7!y:%!#4f&2S2G!sQ$O2O2!s|,?!t86?Q!s|1?Q!sa+g00TRS2HQ1qQ1qQ2HQ1k!s%$ug00TlS2IQ2=!#>W'V4S2Jp,2fxf;!xz$f!#4-0!#6x1!s82!s/$23O1S2K!#5&/2LO!#5?42MQ1~O3S2NfBg00W5S2OO5Q!tN'1g00XHS2P!}M%XhS2Q!z3/C!#5r%4O1O2!tz:!#6~,!tQ9R!tQ&SQ2Nn010!s#$20000f0Q2OO5!w+%1zQ1kf0g00YES2TfB!|d'F!|d$=Q!z$/!|t+CO2O3S2U!|v%g00ZGS2VQ2@!sa$BQ1cfAQ2UO3!u>,O2O3O3!tA$!#63O1O9S2W!ty'!~&$1!~&'}!uZ&XO2S2Y!~n7Q1:fC!tS,S2Z!~~-S2[!t`&!t$328!t$&\O2S2]Q!sO=:!sO&^O2S2_!#3D0Q2Z!#45&dQ1pO1S2`Q1zQ2Pg00[DS2a!w?$\KS2bQ2`Q2XQ!s/%!#4Y+aO1!t/$!s?&2^!s/'\!sQ46!sQ&g00\kS2cQ2`O1O3!s$'S2d!|A$]KS2eO3S2f!uD,3f!v:$!s2$=f1O2O3!#<&$i201rpB1120!vQ$!s$&i212m'pB0121O2i221R!s3$2O2f0!}_&A!~'6B!~'2B!~',!sK,C!sK2C!sK'Q!~I7Q!~D-!|o+?Q2NfFQ!}'1Q!|~$Q!|y1G!|y0!|;JQ2TfF!|6HG!|6%h!z-%Q!|12EQ2h!|19!{W/!{?=G!{?/i!{?0j!zn/2]Q!s72!zg4i!zg&2`Q!y/+!x~%A!x~/!xy5!xs'!xn4E!x52F!x5'g00]k!#:FUGfFfEfDfCfBfAf>!#:F&_?S2kfG!z+'!v]%!s7%FQ1KO3!s4&2s1Q1OO3O!#9i&kfH!s[3H!s[0H!s[/!z;MDQ2NfK!z;GL!z;[K!z;HL!z;%l!z;9JQ2l!z;_L!z;/m!z;0n!z;3n!z;Am!z;<F!#4G$o!z>QkfJ!xH3K!xH0K!xH0!sH%L!sH0L!sH,!xhMHQ2NfO!xhGP!xh[O!xhHP!xh%p!xh9NQ2p!xh_P!xh/q!xh0r!xh3r!xhAq!xh<J!#3}TkfN!x20O!x2,fGQ!#N2=tfPfOfNfMfLfKfJO=!#3`$`CS2sg00aJ!s[5O4S2t!sw$fQ!uY&gg00bZS2!ud%j!sC%0O1g00c3S2vQ1iO1S2wO3O1S2xQ!sO'fSf1O1Q!s?%!#<e&31x!uk$!w]%<Q2=fQ!#N5:!s+%[O1S2y!#D4/2S2z!y:$!#]i4!#TW,S2{!y/&OO2O7!wu'cg00cUS2|!s@&Q2{!u_&c!s+$vQ1wf0O2S2}Q1yf0Q2{O2O2S2~!sE+!s}&Qf1O3S30O2Q1yQ30!#W=$2!ua'41i!ua$4!uaH!#HM0O2S3!#S;$PO1S32Q2>!s%$@O1S33O1S34!sj-!#IS-b!sm01S35!|+'!u{0Q!uv%NO2Q35!uv/!ul'35!ul$36!ul3P!ul%7!ul&7Q1<!wR$EO2S38!uw,!ur52F!w{-RO1S39!sz'!tj7PO2Q39!tj89!tj%:!tj3R!tj%;!tj&;Q1t!t_6g00dgS3!wX2KO2S3=!w/'!s%$34O1S3>O1S3?O1S3!wD$AfMO5Q1uQ!sg&!|N$Q34fLO5g00eiS3BQ2=!|\$fQfK!#Os$!s$7!#7#LMQ2NfT!#7#FU!#7#ZT!#7#GUO2O3S3C!u7$!#7#3SQ3C!#7#^U!#7#,3D!#7#-3E!#7#1!s72!#7#23D!#7#;O!#7#TsQ!#5j&S!#5j&Q!#5?-V!#5?3!#5:2TQ!#4`'!#4D'RO2S3F!{^5!s>$G!#4E-!#4%4T!{O%HO2S3I!{R$H!#4+/!}33TQ31Q32Q34Q!~o+Q!}'7Q!~o1!~]5S!tH%J!|q&JQ!~R?T!~R,!~J+SO2S3K!tH5!s>$L!~P/!~>5U!tK%MO2S3N!tN$M!~A9!}S&TQ3=Q3AfP!}h/T!}h+OO5Q!}c-TfN!}c>!xe5W!xeDU!xe0!ul13L!xQ5!uK,!x:>U!x:0!yX13G!x+5!y7+!wp?U!wp6T!y77T!#7<0!wj5V!wj%O!y7&O!wg@U!wg&Q!wg/U!wg+P!wg1UfO!wg;!#6JLQQ2NfX!#6JFY!#6JZX!#6JGY!#6J$P!u7$!#6J3WQ3P!#6J^Y!#6J-Q!#6J/R!#6J2R!#6J@Q!#6J;S!#6JS!|Q2Y!|QDX!#685VO2S3S!zZ5!s>$T!#68@X!z]%UO2S3V!z`$U!||@X!#685U!|#7U!#68BW!tH%W!|#&W!}F@X!}F6WO2S3X!tH5!s>$Y!}LAY!tK%ZO2S3[!tN$Z!}O@X!}O&T!}O/X!}O+S!}O1XfR!}O<!uI+Y!#5c0!u?03Y!#5c5!tv+!we>Y!#5c0!y'03T!#5c5!xb'!wC?Y!wC6X!xb7X!#5cBZ!w=%\!xb&\!w:@Y!w:&U!w:/Y!w:+T!w:1YfS!w:9!#5aLUQ2Nf\!#5aF]!#5aZ\!#5aG]!#5a$]!u7$!#5a3[Q3]!#5a^]!#5a-^!#5a/_!#5a2_!#5a@^!#5a;W!#E,T!xN$[!#565YO2S3`!z,5!}t$a!#56@\!z0%bO2S3c!z3$b!|O@\!|O1!tD6Y!#5/B[!tA%d!{K&d!|j@\!|j6[!|j7[O2S3e!|mA]!tH%fO2S3g!tK$f!|p@\!|p&X!|p/\!|p+W!|p1\fV!|p:!ty+3e!#4f5!tX+!w=>]!#9M5Z!u}13a!#4m5!xA'!w%?]!w%6\!w%7\!#4mB^!v~%h!xH&h!v{@]!v{&Y!v{/]!v{+X!v{1]fW!v{7!#4kLYQ2Nf`!#4kFa!#4kZ`!#4kGa!#4k$i!u7$!#4k3_Q3i!#4k^a!#4k-j!#4k/k!#4k2k!#4k@j!#4k;[!#CNT!y]-]O2S3l!#4E@`!y`%mO2S3n!yc$m!|-@`!|-6]!|-2l!#4E@_!tA%o!z{&o!|B@`!|B6_!|B7_!|BCa!tE%pO2S3q!tH$p!|E@`!|E&\!|E/`!|E+[!|E1`fZ!|E8!w>/!tE,!w#>a!w#6^!ug7^!#8M6!x2+!vr?a!vr6`!t17`!vrCb!vr%r!x9&r!vo@a!vo&]!vo/a!vo+\!vo1af[!vo5!#44L]Q2Nfd!#44Fe!#44Zd!#44Ge!#44$s!u7$!#443cQ3s!#44^e!#44-t!#44/u!#442u!#44@t!#44;_!#44T!#3q6c!yC%vO2S3w!yF$v!{p@d!{p6a!ze7a!{p8!t1'!{p?d!{p6c!t17c!{pCe!uS%x!{p&x!{p@d!{p&`!{p/d!{p+_!{p1df^!{p6!u:+e!vE6b!u:7b!#D^Bd!u:%y!u:&y!vY@e!vY6dO2S3z!tH5d!v\Cf!tH%{!tH&{!v\@e!v\&a!v\/e!v\+`!v\1ef_!v\3!#3LLaQ2Nfh!#3LFi!#3LZh!#3LGi!#3L$|!u7$!#3L3gQ3|!#3L^i!#3L-}!#3L/~!#3L2~!#3L@}!#3L;c!#NGYg!#Lw0!yu6e!{?Cg!yu$4!#x_%40!{?@h!{?6g!|^7g!{<Ci!tE%1!tE&1!{<@h!{<&d!{</h!{<+c!{<1hfb!{<4!tm2f!v4Ch!tm%2!tm&2!v4@i!v46h!v47hO2S43!v7Aj!tH%4!tH&4!v7@i!v7&e!v7/i!v7+d!v71ifc!v71!~KMeQ2Nfl!~KGm!~K[l!~KHm!~K$45O!~K8kQ45!~K_m!~K-46!~K/47!~K2!s72!~K346!~K<g!#L#Y43!zrAk!yP%8!yP&8!zr@l!zr6k!zr7k!~$Cm!tE%9!tE&9!zo@l!zo&h!zo/l!zo+g!zo1lff!zo2!ur;l!tS%:!tS&:!ur@m!ur6l!ur7l!urCn!tE%;O2S4<!tH$;!uu@m!uu&i!uu/m!uu+h!uu1mfg!uu/!}dMiQ2Nfp!}dGq!}d[p!}dHq!}d%!|S&!}d3oQ4=!}d_q!}d/>!}d0?!}d3?!}dA>!}d<k!#IWV!z_%!y%+!zK?p!zK6o!zK7o!zKCq!zK%@!{j&@!zH@p!zH&l!zH/p!zH+k!zH1pfj!zH0!u4+q!u46p!u47p!u4Cr!u4%A!u4&A!u4@q!u4&m!u4/q!u4+l!u41qfk!u4,!|TMmQ2Nft!|TGu!|T[t!|THu!|T%BO!|T8sQ4B!|T_u!|T/C!|T0D!|T3D!|TAC!|T<o!#F_Ys!yv6r!yv7s!yvCu!yv%E!yv&E!yv@t!yv&p!yv/t!yv+o!yv1tfn!yv-!tg2t!tgCv!tg%F!tg&F!tg@u!tg&q!tg/u!tg+p!tg1ufo!tg'!{]MqQ2Nfx!{]Gy!{][x!{]Hy!{]%G!{]9wQ4G!{]_y!{]/H!{]0I!{]3I!{]AH!{]<s!#hr_v!yQCy!yQ%!$:6%4J!yQ@x!yQ&t!yQ/x!yQ+s!yQ1xfr!yQ+!tM;z!tM%K!tM&K!tM@y!tM&u!tM/y!tM+t!tM1yfs!tM%!zvMuQ2Nf|!zvG}!zv[|!zvH}!zv%L!zv9{Q4L!zv_}!zv/M!zv0N!zv3N!zvAM!zv<w!#A'W!y74|!y7%!$;]%4!$;]@|!y7&x!y7/|!y7+w!y71|fv!y7'!wJ7~O2O3!|X$!tW$}f0!s5$p,6Hb!sO/p+01AO2S4Pg00fmS4Q!s[,~!t%14PO3S4RO3S4SO2!}_%f0Q4SO3S4TeQ4Tg00gGS4UQ!%3W%!$QV$!%2B$4VO1S4WO2S4XQ1yQ1w!x#$S4Y!vP&4!$5z%1w!$Pk%!sS%Z!vM'S4[!s/'\!sY&!sg%]g00goS4^g00hKS4_!sc%f1O3pB0000i252Ha!wr$5S4`Q4]Q4^!tD'Z!wU05S4ag00hoS4bp,1SQ39O2S4c!sT%p,1SO2S4d!sc&39O2!s1%g00i`S4e!sZ-f!t#-!u+$gQ!sz$F!$S<$4h!sz+FO2S4i!yO'!sC$j!tm'e!sX-k!sx3l!sx$2s1!sG&m!sy'2s1O2Q!sl0!sL,n!sm3of4Q4Qg00j@S4pg00jfS4q!w#'O2Q4YeS4rO1S4sQ4[p-0!s%+Q1c!s%32bg00kGS4tg00l3S4ug00l_S4v!$Y}$mHS4w!sO$!$Su$AO1S4xO1S4yO2S4zQ!sO$Q!sJ%3>O2S4{!s4&2?O2S4|O3S4}O3g00n1S4~O2S50Q2bQ4tQ4u!se04xO2S51!sy14O2S52Q!sn$53O3Q!si%4!si&!s/,0!s/4!sJ~Q2cQ4t!$u:-!s$9Q1m!sN$g00n]S55Q1cQ!s+$g00o;S56Q1cO1f2!s;,YS57Q1cf6O2S58f6Q!sJ&O4S59O4f1!sQ%Q!sL%!v<$:f3!s5&5O2S5;O4S5<O4S5=g0107S5>!sh$g010US5?g0119S5@!s;'1dS5Ag012CS5BQ5Bg012cS5Cg013CS5DQ!sQ&Q5AQ!sG$Q!sB%gS5E!sB:4KS5F!uG$156S5G!z'$wO2S5Hg015YS5Ig016@S5J!sA$!%:T%2S5KO4g016cS5LO7S5MQ!t29Q!t,$Q5Kg017CS5NQ!sp&HO2S5OO4Q5LO7O7Q2vQ5BO1Q5?!ty:7jS5P!t19!tH>g018NS5Q!tS$!tH%GO2S5RQ!uc&KO2S5SO3S5TQ5I!sJ'!wf$U!tl&!uQB!t&%U!sw'OO2S5VO3S5W!sw$R!uZ+S5X!u]BQ!uXVQ!t6&!u/%3!wg+Y!u4OY!u4'9O2S5ZO3S5[!s|$U!u4-\!u4x!w=%!t|J[!vq4]!tcDD!tcVH!vq-!}q$^!tA&S5_!sxY!w-%^Q5OO3!t'$!w6$2AO2S5`!t'+ag0191S5b!sq7f8O6S5c!|=F!uk\N!x`,S5dQ!tV:9O6S5eO7S5f!tW~!xT'S5g!tW;:O6S5hO7S5i!tW~!zZ'S5j!tW;;O6S5k!w^/!z4]!y@+KO3S5l!|#Il!tx$`!|#-mO8!s$1g019U!sj,CO2S5ng01:7f0f2Q4QQ2Pg01:iS5oO2S5pQ!%3M%1;If0f2O2Q5oO3dg01<5!|$$wf1O3O4S5qi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#Im$:i2;4__x3!s4$;i2<4__x4!s4$<i2=4__x5!s4$=i2>4__x6!s4$>i2?4__p!sz%?i2@4__p!sz%@i2A4__p!sz%Ai2B4__p!sz%BS5r!#BYA!#KD&f1O2S5sQ1yf1f5O2O2g01<TS5t!sF$:f4!#9E%uf5!#F@%:f5!#8`%v!#>A$wO2S5xQ!sY+6!sE&yf4!sY+4!#7,%zf6O2O2S5{!sV0!t1$|!t11!sV$}!#?r$~O2S60!u+,!%5O%!t&&f9O2Q2AO2f:!#T3'yQ1wf9O2S61f<O2S6!s=$61f>O2S63!s3&@O2S64!#NJ+1:f8!s\%!tY$yQ65!t#$!#G-0!s+J129!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$BS66f!uc+!$t,%9O2Q4Z!#Mc&Q4fQ1wO3S67O2S68!sS/F!vm$!sS0k!sS&!uP$:!sS-!$~f%!sT1n!sT&;O2S6<!v;+!#Rk&O2S6=Q1v!#R{'!${G%6>!s8'!s~$!$~q$1Sp+01I!#UD%p,4HdFs!s,$S!s,&Fp,3Hlop,3Hs1p,2HFp,2HSOBi2C7__arith!|p$Ci2D7__sat20!s7$Di2E!s7%16!s7$Ei2F!s7&7!s7$Fi2G!s7&8!s7$Gi2H!s7&9!s7$H!sp'I5heq_c!s5$I!yt,wQ4R!#TA%R!$8t&,4Hl15p+01BQ!#Rc,p+01@!#Si7!sQ$O2O3S6?O3S6@!#Rr'1Q6@O3S6AeQ6AQ4XQ4\Q4`Q4aQ4cQ4gQ4hQ4lQ4mQ4oQ4sQ4[!}u&!#Ix%!#IX&!#He/!wR$Bf1!#I3,6CQ!#HV%!#9AR_!#7JA^Q5NQ5K!#7J+6D!#8~'6DO8Q5nQ5q!#6A$!#65$!#6+$!#5|$!#5t$!#4A+!$}W%f1!}}'!#4H&2!#XZ1!|g&f0!z1++01Jf~O3!yA%!xD%!y'%!xx%!xm%!xb/!xY,vQ6?Q11Q1AO1S6EO2!xE3A!xE<C!#]&$S6F!xB+2Q6FO3S6GeQ6G!xBG!#7H%!xB4!x<$1O2S6H!x,D!wkC!#B{&6EO2S6I!#><&6J!#?JZ_!#>u:3O6S6KO7S6L!#>xC_Q6JO7S6MO8!yAH?!#:k&vf0!uA&N!y=%f2!}j-!{i%OQ1vf2!sM$!#7e3!yX'?f0Q1y!xL<K!}k%P!~X$Q6Pf8f9O4!yySi2J2H!#4a$Ji2K1!sC%K!{F'vf1!uB&QO2S6Rf4f!z?'6?!yl/?O3S6SeQ6S!#30J!yi3!y_E6M!w{F!~qG!z+$39O2!z%+TO7!xSCS6U!~h,6N!~b0!#^j$6V!~f1S6Wf0f:f8O2!w]Mi2L7heq_len!s7$L!t71!#eP$fy!%SwQzO9Q!#gh'1{f{!%Pr&=!%RI$6XO2Q22!sy%O1!#h>-!sT/1Q1]O1S6Y!s\&Z!s\&2s1!s[@3!s^$!%R&%S6[!s]'!t:?N!sS&\!sS$g01<nS6]!t5?23!t0+^!s[$Q2zO1S6_!th>b!sY+`O!%b[1=!vk$O!#k[$6a!uUAaO1O1S6b!ss&c!tN&FO1S6d!sa>\!tN+e!wH'cty!u\@y!sY+f!sY&!#A2%!s[$!tn927!wE-g!s]&1FO1!%MR$!s$/!#q`L~Q2Np+01!%TCFp+01!%TFZ!t2&!#qi/f7O!#qM0f6!#qB[!tj$!#qE,6hO!#qE,6i!#qE1!s72!#qE26h!#qE:p+01!%T$Rz!x@,}Q!}\A~Q!}F@~Q!}-@~Q!|x&Q!|s6~Q!|`$!|X4~Q!|E$!|'4~Q!{h$!{`4~Q!{MA~Q!{:@~Q!zzC!ss-!#Fq$!v1?!sH&!v4>!sH&!v7<!sF&!v:7!sA&!v=7!sA&!v@7!sA&!vC?!sI&!vF>!sH&!vI?!~CLp+01C!~F&J!~FJK!~F^J!~F3;!u#$!~F-:!~F`K!~F/!$nQ/6!$nQ26!$nQ@6j!~F?E!$+`W!sd'B!zvDC!zvDC!zvBC!zv=C!zv=C!zv=C!zvEC!zvDC!zvB!sw2D!u}DD!u}BD!u}=D!u}=D!u}=D!u}ED!u}DD!u}?!}sPG!}s&N!}sJO!}s^N!}s3?O!}s2>!}s`O!}s/l!}s0mO!}s2!s71!}s4l!}s?I!}s`F!zRDG!zRBG!zR=G!zR=G!zR=G!zREG!zRDG!zR@!su2H!uYBH!uY=H!uY=H!uY=H!uYEH!uYDH!uY=!}'PK!}'&R!}'JS!}'^R!}'3!%WG2fB!}'`S!}'/n!}'0o!}'3o!}'An!}'?M!}'`J!z-BK!z-=K!z-=K!z-=K!z-EK!z-DK!z->!ss2L!u7=L!u7=L!u7=L!u7EL!u7DL!u7;!|=PO!|=&V!|=JW!|=^V!|=3!$Jv2fF!|=`W!|=/p!|=0q!|=3q!|=Ap!|=?Q!|=`N!yd=O!yd=O!yd=O!ydEO!ydDO!yd<!sq2P!tr=P!tr=P!trEP!trDP!tr9!{VPS!{V&Z!{VJ[!{V^Z!{V3K!{V3J!{V`[!{V/r!{V0s!{V3s!{VAr!{V?U!{V`R!yG=S!yG=S!yGES!yGDS!yG:!so2T!tU=T!tUET!tUDT!tU7!ztPW!zt&^!ztJ_!zt^^!zt3O!zt3N!zt`_!zt/!%7z/6!%7z26!%7z@6t!zt?Y!zt`V!y&=W!y&EW!y&DW!y&8!sm2X!t8EX!t8DX!t85!z:P[!z:&b!z:Jc!z:^b!z:3S!z:3R!z:`c!z:/v!z:0w!z:3w!z:Av!z:?]!z:`Z!xeE[!xeD[!xe6!sk2\!skD\!sk3!yPP_!yP&f!yPJg!yP^f!yP3W!yP3V!yP`g!yP/x!yP0y!yP3y!yPAx!yP?a!yP`^!x@D_!x@3g01>:!wO2hO2S6z!uh,g01>\S6{!sp$cQ!sA-3Q2Q!s6/2O2!xF5!%>{1PQ!sp+!sN1j!sN-!z$Qf!z$&m!z$8f3!ycRm!yc3^!yc03^!yWVn!yW/|!yW0}!yW3}!yWA|!yW?h!yWR1!wQ8k!wQ/S6~g01??S70g01?`S71g01@hS72Q2=!sU$g01AnS73p+01dg01C2S74Q1cQ2b!t'$!v22p+01lO2S75!u}&S76!sQ'!tV0!sK$7!sA&2F!s/%f\!s-&[Q2c!$:&$!$]3'g01COS78!s0$DVS79g01EYS7:O4S7;O3S7<g01F]S7=g01GeS7>g01HmS7?!&6C/!s%Y4yO1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7RO1S7SO1S7TO1S7UO1S7VQ1>O2S7WQ1D!tU$?O1g01J5S7XQ1wO1O4S7YQ2bQ!w~$K=S7ZQ2eg01LES7[Q!sL&Q!sT-!w#$71Q7=Q7VQ1wQ2@Q!v>/!tG%]O1S7^O1S7_O1S7`O4S7a!s`->g01M7S7bQ7?Q!sO%cg01N?Q7`!#38-S7d!u9&e!u9-!t^/f!s|'!tg/d!tg0!tR%gO1S7hO4S7i!sP'ZQ2eQ7[g01O!$#P$!vX$jQ!te&!u;$kQ7Xg01POS7l!te%1O2S7mO2S7n!tW/oQ2cQ71!{|$7pO3S7qO3S7rO3S7sO3S7tO3S7ug01PmS7v!|,'!$H:%Q76p+01Y!$>F2jf\O3S7wO2S7x!}F%f[Q7wO3S7yeS7zQ7y!sZ0!$9I4!ty${O3S7|O!$8&&]Q7|O3S7}eS7~Q7}!$>s]!$>iE!$V3\!$[w'80Q6KO7S81!$8|+_!$=XP!$Na&0O2f1O2S82Q5s!$=6768!$6t%HS!$Ce&i2M!$I<$3!$8D$Mi2N!$J9%!$I^$Ni2O!s7&!$I^$Oi2P!sY&!$<x$Pi2Q!s7&1!s7$Q!sp%!$8_$!s+$IS83Q!xB%!w]L!$CL4!$HS$!w\,!w-FZ!$Xn'!vn9!$uR&9O2f!uD%C!u3-N!ug%!u\%!uQ=4!uQS!$VJ+!z3l6K!$bWaZO3S85Q5Ig01RBS86!s?$!$fu$=O2S87Q1eQ4V!~f$88!z~+9!$F<:4O6S8:!$bm/89!{@JB012@!$Yh,uf1!{N$vQ1:f0!$Tq+!$L<$!s>&1!s>,!{d5!s+$@f0Q67!xb%!$yM$!{v,4!xl[;!xlY!$wt@Q4tg01ReS8<Q4|!$v`,|!s/'z!$vX&?O2S8=O!$vR&O2S8>Q!$w?0g01SQS8?!s1%T:S8@Q1cQ7l!$qi'1O2S8AQ4zO3S8B!s\+T[S8C!s1%UDS8D!x|,EQ52O3S8F!$wy$8G!$wy&8H!tK&!s/,>!s/4!sJ~!$wy+S8IO!$w|GQ5=!$O|^g01UmS8J!|?$OQ5YO3g01VPS8K!|O'!#G,'8L!|G+M!$nY}!$hb'8NQ5cO7S8O!t<D!$t+~^!$huG85!$s[28P!$s[}!tcP!$s[,8Q!x$[M!#7J^K!$r{+!$rp'8RQ5eO7S8SO7S8T!tf[dQ5hO7S8U!sg[gQ5kO7S8V!sgZ80!#9<:<O6S8WO7S8X!$pL`^!$pL,!#;;'!$vd$4O2S8YO3S8Zg01W7S8[!w>1YO3Q87O3O3S8\!wB+]!yOB\Q5NQ85!yO-^!$q'2!$`dH!s+$;!s+$<!s+$=!s+$>!#;s/B012A!s+$Bi2R4__p!$on$R!#9eD!#Rl&f5!$[B$!#Rc'8_!#<d&wf3O2f7O2S8`!$n,+5!$n,$8af6!#<t$5yf5O2S8bO2S8c!sO,7!$o-$8df3!#=E'3!$nV$8e!$M3$S8f!sV0!t#$g!$o^&5z!sL'h!ta,6O2S8i!#>W+6f:O!$n|%<!sS%j!#GD+:O2S8kf>O2S8lQ1uQ8kf@O2S8m!sJ,8O2S8nfBO2S8o!s~%f9Q1:Q1:f9!y>$!#U#$f:!'8P,S8pO2S8qQ1yQ8p!sQ%!uP%rO!$oTX!#@I0!$oZS!s+$Rf0Q68Q6:Q6<Q6>Q1yp+025!#^c'2S8s!#Vt'!$m{'!sI%2lop,1Sf9p+01j!$n$ND!#A{XO:Q2HQ1m!&n^$8tQ8t!#[S&hQ8tO1S8ug01WZS8!#Pn&!%k>%g01XZS8wQ!#Y~$eQ!#Yy77{!%;[&!#Yg6m!s>+!#Yd']Q!#Yl'!#Yd2Q78O3Q79Q7:O4S8xQ7WO2Q1D!#^k$!#Tv$O4g01Y^Q8tf0O2S8y!#bp%cg01Z@S8zf0O1Q8wQ8x!#Sp'2O3S8{O2i2S2bs!}q$SO2S8|eQ!#\b+Q7;Q7YO4S8}eQ70Q71Q7<Q7\Q7t!#S3%1w!#Rj&Q8w!sU$!t-'S8~Q8~O3!sv4\O4eS90!sv-aQ7sg01[=S91Q1cQ76!v<$HQ!wa/8uQ!wT+mQ22!&Uv$@O4Q8yO3S9!tU+!ud$f^O3!#_i%SO2i2T1z!s3$TS93g01[[S94!td+25Q2AQ2CQ75Q76f\p+01]!#H5y!#H&+51Q4}O3S95!#FH$96!sH38?!s+$@Q!#Gc%!#CZ$97!#G^$98Q!%@$+99!sc&!s/,6!s/4!sJ~!%@$R!#G&aQ!#F}+KO3Q8KQ!#Fh'!#Ac]cO7S9:!#F8e!%9RD!%87[!%7W<aQ5e!%6LF!#BUD!#B6[5jQ8WO7S9;!sg,m!#?k~!#?k+!#?cU1!#os/1uQ6Of7O2Q!#?0'8d!%-V&5}!#>N$!s?'g!#?h&!$e1$9O2S9<!sI&!#>n'5O2S9=!#>n+5!#>n1Q8lQ!#>M$8kfB!s`-Q1:f9f:O2S9>O2Q1yQ9>!%-K\!#=uv!#=c6!%+`$!#=g%!#=c~!#=c0!#7N[Q!#7E@!#6{$97Q51O3S9?!%P-0@O2S9@Q4|O!#7%+A!si3!%Pc2AO2S9B!s[1C!#6A&!s/+A!s/4!sJ~!#7^JS9D!%-12!%-7,3O2S9Ef2Q5:O4S9Ff!sK2!%P~%5Q5;O4S9Gf5!%-a+O4S9!%%\aJ!x,$7O2S9IQ8K!#Sq,!#4uY!#XAD9!%&g'9J!sVA9IQ5IQ!%'?+9KO7S9L!#Vgw!%P#-PO2S9MQ5SO3S9N!%Ix,ZO2S9O!#W3G!sw%9OQ5VO3S9P!up$M!#Pp+9Q!u=w!t6%!%3a'!#WTJZO3S9R!tq$!%T8+S9S!tqxN!tqN!tc&!vV/T!zX{N!us,S9U!#X4:7O6S9VO7S9W!tW~!ug'S9XQ5c!%OM~!wO+S9YQ5e!%L$E!%/1M1X!%/1'O7!#@U-S9Z!#@\a!#@V0!#@D;zQ1cf4f0O3S9[Q1uQ9=Q1vf5!%58%S9\Q5xQ5{Q!%GO$8n!#>z$]!s3&<O2S9^!s3&>!#@0-8O2S9_Q1yf8!&Rg2!s+>S9`!#?CQ!#?=/!#?1,fe!#>}/!#|i:25O2S9aO3f7fc!#?9;!#?3/@!#?3XS9b!#y-S!#?#+!%By76Bf1Q9EO4S9c!#yBH8\Q8KQ!#a0'!yvM!yI2!#\8%0!#bP$9d!#\;%1!#_\$!#\;$9eQ9eO3!x25f0!#Z<0!%B>/!vpPf!$&6675O3O2S9gO=Q1:Q76!%f#$9hg01\dS9iQ76O1S9jO6!#U_>!&FM&!#X&%VO2!sn$!#Up-!#Um/!sO'`O2!#Uv-S9k!#WM3aO4S9l!#XE-fQ7rQ!$,H+Q2FQ2E!$9{'f\!%tA%!#q4+9m!w&%np+01U!#F#UQ!#}IW!$'b-!#@XD!#hl2EO2S9oO3S9p!#5L&!$+MN82!#L2+!%sS%9q!#{h6f0Q6:!~X%2HF!yuOS9r!yx/!$'o~!$'o:9o!}SB!$'o%2E!$'o\!$'l~!$'l~!$'l-SO3S9sQ5IQ!$'I+9tQ!$'-$S9u!zgJ!#E]$pQ!zV%v!sv0!$'iiK!$'i/S9w!sA%Q9q!x3$!$'mC9!$'m'FO2!{=,4S9x!xmyU!#3r1yQ!&%\'!$I@+!zD%9m!u2'S9z!s/'{!&$q%!&%A$!sY&!&%F+!vO$5S9|!&%@/!sp,!up$5S9}!zG/f3Q4rO1S9~Q9zf7!s3%:0!#S|;!#Sy2C!s+$EQ9@O3S:1!$'r$:2!#S1$:3!sV&!$,z451!$,d+:!%{u&!s/,3!s/4!sJ~!#d8T!#S05!#SP%:5!#>z&:6!$=tZ!%zjC!#QU0:7O7S:8!#MKws!#N[/!#OkG^!#MK+:9!#P{}!%wXN!#Pm-::!vH}!%y=P!vH/;!#N%Y!#P@<6O6S:<O7S:=!t&Z80Q9VO7S:>!#OnZj!#kh$:?!#ODC!vz@p!#A++9pQ!$&Z%KQ!$?$$!$>u$!$#v%:@O3O3S:A!wNH:AQ5NQ9v!#P:7!#P5Y!#P/E6R!$$V+1Q1KO2!%q30OO2S:B!%e/$S:CQ5tQ5wQ!$$r$!'e`$:D!sh,3!$%@$:E!#ip,3!sL%F!$$G+7O2S:Gf8O2S:H!s=,5O2S:If:O2S:JQ!#Q%$!$&?&2EO2S:KQ1:Q:KQ26f8Q9mO2S:LO2S:M!#:J$:M!sF'EO2!#ieS!#Q<<!#Q6:!#Q4&Sfhp,1Fff!#PkH>!#=h$i2U!$Jf%!$Bk$U!#=a,!#=y;i2V!s[&!#Fp$V!sa-!$$,/!#LaIe!#~L5!#Lf$8{!#LO+!#LL3fO4eS:N!#}k0qQ!#},/iQ7pQ!#}$$9nQ!#}$1!#|^2]!#Mf-!s-$TQ!#|Q-F!&VY'p!$a~$f\Q9nf[ff!#I6S6UQ6Wf0fefcO!%a2-!#mK~!#mK:!#j59!#j'$!#=i/4Q5;O4!&;Q$!#ir&!#ime16O2S:O!#im~!#im,:!#b;':P!#5dAO!#_$,tO2S:Q!#5o'!tn+!#_#~!#_#,!#^s+yf5!%fc%Q!#][ld!#][6+023feO3f8fb!#]I~I!#]FY!#P23C!#R^I!#<#4!$?P$:RQ8KQ:R!#RwA!xC/!wh'!#]C0EO2S:SQ26f1!#]<&:TQ:T!#]<0f0fe!#N'%!vUZx!#\i$9n!$43$9iQ9nO1!#\^Od!#\^Jh!#\^0!#753iO4eS:U!#6{,!$cM'!#7$%1:Q77!$1|,:V!vY+f0!&'=$:W!#6v%!#\WX!y'B!#4PU!$0s%!&7c%:X!$0v/S:Y!#DxZ:!#LAD!$c:-:ZO7S:[!#VjN:X!#4i%!w7+O3S:\Q8KQ5H!s~+]!#4lO?!#4H,!$,[&0f!x:$^!$FC,:_Q1uf3Q1yf2!#C<&`!|2-Yf2f3O2!xy/a!xn&b!#5$??f0!#Tt$!#jp%!$B?/!$'6%O5!|\Z4eQ:V!#d/%7jO2S:cO2S:dg01]ES:!sD$:c!#WzG!se%f!#Wu+7j!#Wp':c!#Wp':g!s/'h!#Wp/7j!#Wk3:i!#Wk/!sk,!v6$5S:j!{{09~Q:gQ!#W]&!|%\!{FE!zR/!#=%\\!#KdH!$OE$!#LS'fO3S:k!#PB,l!{3[:_Q:`!$4&+:a!#IB%a!w/$O2!zSM8O2S:m!s0$!zV+<p+01m!zV0!#H6G!s+$!#H'63O6!$EG0nO2Q8~O3S:n!#7>3oO4eg01]hS:o!#7@$O2S:pO6!s$/g01^IS:q!s`/!$u0%YQ7uO3O4S:reQ:rg01_PS:s!sB$!t8'lQ8xO3S:t!s['o!s/'!$uw'!$vR'!$vd'a!sA4Y!#9#&!#\S-S:uO3S:vf0O4Q!tp+lQ8xQ:vO4S:weQ:wg01`^S:!$u-$!%$4&fQ2XO2S:y!%%h6p+01!%WT+S:zO1S:{O!%4s3fQ2\O2S:|Q:{O3S:}!sG6^O2S:~!%%x0!t-&S;0O1O3S;1!s^56\O2S;2!s^$D!sL%!tM66cO2S;4Q6dO3S;5Q4^O2S;6O2S;7O2S;8O2p+01bQ:xQ:}Q;8p+01aQ:xQ;1Q;7p+01`!s4$3Q;6fK!s1$5Q4^f?Q1~O4!s$'!tG,!vN%!$OH'f!$OH/:z!s/&;0Q!$O%1^Q!$O1'c!}z$!#a`,!$O%/;9Q7VO2O1S;:!w7/:|Q!s72~!tX&;9Q7k!%,g%!sD+!vX%!sD&X!va$S;;!sL44!sL-c!sD&4!%0:$!#jG$;<eQ;<eg01a9Q;9!xB&b!+lJ&1bAS;=O2S;>g01cIS;?!uv$=Q1}Q7VO4Q2bQ;>Q!s=+28!s=9:Q7k!s=51NQ;;!s=56bQ7cO4Q2cQ;>!vi/S;@O3S;AeS;BQ;AQ:x!#4g+!{J7o!{J,;CO2S;DQ1yQ;C!#x9,BO1S;EO2S;FO2S;GO2S;!#Xb$!t#+!{=0oO2S;IO2S;J!sr$I!sr&6YO2S;KO2S;LO2S;M!sj02!t'$NQ1yQ2FQ!t9%OO2S;P!sM/f_O2S;QQ1yf_!&5L$;RO2S;S!sK0!{i$TQ1yf^!tJ'!u6$UO2S;VO2S;W!|6&XO2S;!tf$ZO2S;[!{e$DQ;G!%%U2mf_O3S;\O!%$g&^Q;\O3S;]eS;^Q;]!%%R@20O2S;!si$`!si+`Q;`O3S;aeS;bQ;a!$SKe!#n-;BO3S;c!s='F!$BU/!#YM&2S;d!#nP$;eO!$B_';f!s|&!s/]!#mF8!$+u65<O4S;g!#lyY8NQ9V!#UtE!$QVC!$oMD!$n2D!$S-E!&_5Di!#hZ\5kO7S;h!#J3IHQ5I!$0`+O!$QFl!$Q@;S;i!{3B!$Q#$5O2Q!&Y9'5yf!%#F+2!%+U$!&Y+$;j!sI'|!$iJ&8e!sB'kQ1uQ9=f:O2Q62Q!&X2$:Gf@O2S;l!#5u+1:f8!$g}'9>!#5p'mO!&X3v!$PZ;S;n!$P]-!#5-%!#3S%!$gW'!&gt$;oQ6>O2S;p!$gy%!#E0'O2!$gn/8!$4X'p+01m!$Q/NB!#Er,!$50N;qQ!#5r$!#55%UQ1=Q!#9A$r!#Ll+;E!#Ll';F!#Ll';!%5H%S;t!#Ll/;E!#Ll3;u!#Ll/!sk,!#Ll%;v!#[}G:0Q;s!zQC!$Rd98A!$Rd$;w!s=&:1Q;eO3S;x!#6F'y!#5h&y!#5h-S;z!$a%M!%$3EX!#dKZcQ8SO7S;{!sg[d!#OKXW!$/d0;|Q5hO7O7S;}!tX[g!tXYT!tX2~Q5k!tX$<0!#7-]!s@:9Q8W!t'%!$:+I8!#R?1eQ1BO1O3S<!&PW'<3!#7\i!$a|c8_Q5xQ1uf!&eV+f3f7!#4d&<4f!+\7$<5!#71$!sL&8dQ4ZO2S<6!&<h$S<7!sF1g!sF&8f!#7A$<9!sF$I!sF&5}!sF&:!&2[$S<;Q1y!#8%%6!$y$-7f8!#Fy+<<!#EH$<=!#8%i!$acE7Q69Q6;Q6>!#4f$p,2loO2S<>!$xU7;!$xU+?!#7b'!#7T7A!#7T,U!#7ZK!#VH64Q:xQ;MQ;Z!s/$JQ;L!#7w0!#eQ~!#\+0!#[mEX!#@K'!#c8Wuf2!&e#$0O2S<?O!$C,'Y!$J/$S<@!$;#5!#['+!#Zv1p+01m!%?k[<A!#<$56YO2S<B!#<$+6Y!#<$+K!#<$'<C!s/'D!#<$/6Y!#<$3<E!#<$0K!#<$1<F!#<$J<C!xU]Y!xUI:X!#5V3]O1O3!#5S'G!xhI!tw&:_Q1yQ<@!ul3!#q5'!}+&!#`5%?!$HO/!|fgPQ;Y!s/$NQ;O!x]0!$I51!sA/;rQ;tQ;uQ!#@cTQ!$FwW!$EYJ9pQ5NQ!#:%'!$EKX9wQ1yQ9q!#CJ2!$D{/Q!$D_/!wPgSQ;X!s/$QQ;R!#58Y!vxU!&ls-!%UxIS<H!#4`&uQ2}f1O!%Uq8S<If0Q1vfhQ6EO2fhff!$WEZ!v,~!v,1!#A^96KQ6J!#U&,6T!$StO1uf1!&jM$6V!vF5!#kb&fh!vCa!y^&WQ4^!s/$TQ;V!vWSQ<HQ!w}%yfgQ1tO2fgfe!w}iU!#^B'<J!#95,!#N7,U!#95+K!s/'L!#950!#N74<M!#950U!#952N!#95KK!yNv!#>s@^Q5NQ!$1&6!s]F!#9{/A!#9{,!zZU1yf0!$1$&1yf1!vd3!zh3jO2fjfh!#:+o!#lW&S<O!#lZ'!#dz%g01ciS<P!#l\%g!#l\/;C!s/'IQ!#l\1_Q!#ld'c!vj$O!#l\9<QQ7UO2S<!'+z%<RQ;FO!%+U&!#gD&<PQ<QQ7]O2S<S!sO&SQ;K!sO;^O2S<T!sO&T!sx>_O2S<U!sO&U!&w<$!sO8gO2S<V!sO&V!wl$O2!#m@0<WeQ<Weg01dmQ<QQ!#m;%oQ1cO2S<XQ;?!s4%Q7UQ;F!#lD$!s=0]Q;K!s=6^!sT9_Q39O4S<Y!s@4gQ;U!#m4$<XO1S<Z!wD,S<[O2S<\eQ<\Q1~Q4^eQ4^eg01f6!xS&h!%BS8;_!%BS=20!%BS4`!xz,!xr@Q<ZO2S<]eS<^Q<]Q:xg01g?S<_!#wu$20!tg&iQ!%w7A21!#O:,`!tv81!tv5a!t~,!zjBaQ;?g01hGS<b!'@z$iMS<cQ!%tf$1!&w2$!,j2$<dO3S<eQ2eO4S<fO4S<gQ1uQ!uK-!su$Q!sp$Q<c!%tT%1=O3S<h!s^&iO4S<j!s^BeQ1DQ!t>%k!s^&lO4S<m!s^Bd!t>,n!s^&oO4S<p!s^?nQ5!sK$qO4S<r!#pU$<sO2S<tO2S<uO2S<vQ:x!#MT&:Q1;Q<`!,e<$<w!$HY$2S<!sG%:Q<wQ<dO2Q:!|2$y!#q-2ofaO3S<zO!#pC+<zO3S<{eS<|Q<{!#q-A!t:$}O3S<~!si+bQ<~O3S=0eS=1Q=0!$aa&>O2S=2!$a\,>!#;f'!u4$=!&#x%S=4!s/'5!$aZ0>!#;i3=6!#;i/!sn%7!#;l/=8!#;l:g01jSS=9!{Q89!{Q,=:!t#$!t2&=:O2Q=7!t@';!sd8!%RM,=;!sd$!#iY0!$c5%5Q4rO1Q4[f8!$c2$=<Q=4!#dSS!%7N'!#t1-;d!|r&4~O2S==!s[&!s/]!#smG!%6:4;!'_s-f6Q59O4O!$K@D!s=:!#WOD!%]J/KQ8YO3Q!%]7/!$K}$]O2S=>!s4'aO2S=?!%]M+=@!$5'&!#bwB!#rUE!#@\-!,r:&O3S=A!t24_O8S=BO8!#eoZ!t[E=?!$7T'!%/8E!%5vD!%4MD!%32|IQ=>!uD+e!$Q,[9UQ5h!sd]XQ!'Vi0!sdQYQ8W!#GCK!${v61DO2S=CO3S=D!#ZI&=E!#yX2!%Kz~!%KzE!#:J':f1!#gL-4!$`t$!&:E$2Q=7Q6O!#8J&F!#6$%1uQ8if7!#zE%!%3&&!#H|$9O2S=Gf<O2Q63Q!'Rm$61fBO2S=H!tE+f9!#;]%!#7$-!s+P!#h^e!#yd&!#y?'>!#y?,!s5%2lo!$Tx0!#9S9!+@S+S=I!#;:%Jf4p+023!%KwUi2W!$aH%!$@s$W!#L9,!#L]LW!#Lc-S=Kg01kDS=L!#@''=M!,53&cQ1?!$JP$=NO1S=O!s<'!ub'<}!uV+P!s<$6!sX$;Q=P!sr&QO2Q4e!s6'!&?t+S=Rg01keS=S!sS,TQ=3!#K7+4e!vs83O2S=U!tF+V!sb&!'}F%=W!#=[/S=Xg01lLS=YQ!sQ+ZQ1y!uP&2S=[!t@$!s7$!t@:4O2S=\!t@+]!sm&^!#?P$=^!$U0$!t@+_g01m3S=`Q!sQ+aQ=N!vZ'!yA-9a!s{+b!#@H%w!v?,cg01mYS=dQ!sD&S=e!sn,!tz:!+RD+S=f!sz%=f!sz,g!wc$!s?%S=h!so>7!so-i!sV&jQ1cQ=LQ!-+[&=kQ!y&,_!xo-`!xd%!sN+l!xg/mQ=S!sA,n!xb0=l!x5&l!x52oQ=Y!s[,pQ!w}/!s[%v!s[$!wP0qQ=`!s[,r!wK-`!w00sQ=d!sN,t!sN,=lQ1_!sN,u!s_$!s=%cQ=!,bu%!s[$v!v$+!s;%!v%+L!v%$!sP-w!v&/xQ=S!sB-y!v'1w!v'&w!v'2zQ=Y!s\-{!v+1w!v+&w!v+2|Q=`!s\-}!v,-L!v,0~Q=d!sO,>0!v--!%-5$!sP'>1!sa$c!t:$!v/&S!s\&2!v//S!v/-@!v/'!sP'3!v/->4!v/%!sB'5!v/0>3!v/%>3!v/1>6!v/%!s\'7!v/0!s\%v!s\$!v//>8!v/%!s\'9!v/-@!v//>:!v/%!sO';!sO,>3!%@A&!sP%<!sa$c!t:$cf5Q4QQ4pQ!+-=%!u%$Q=3eS>=O1S>>Q1!,[W+!sD%S>?f=Q!sE%@Q1uQ!%G['!sE&AfE!sE&B!#<L+!+P2$f@!sL+CfM!sL&D!sL,H!sL%H!sL+E!#Ps12Op+01BO3S>!'\Y'p+01AQ>FO3S>GeS>HQ>G!#PyARO2O3S>I!si/CQ>IO3S>JeS>KQ>JQ=2Q=5Q=6Q=8!#r&/<BQ<DQ<EQ<FQ<JQ<LQ<MQ!#dn7:fQ:hQ:iQ!$Z30!#@s1!#@v9!#N[6!$CK$7@O2S>L!s:&98!#No&!$4?,!s8&d!$DE&!&8L$1!-:@$!+1A%>MO3O3S>N!#OB->O!tB&>O!#Nd-!$rwC8f4!%]]-!#Nw48!#Nw,8!s='7Q1cf7O2S>Pf8!s5&8O2S>Q!#cl%>R!%2IZ!#F{E!#Nm$AO2S>S!#Fm&>T!&0^$>!&0^D!s=8g01n?S>V!tcU=A!$eh/O6S>W!#IBH=@!s`$!{X$!#QT$=AQ5^O3S>XQ>SO3S>!%0L&O8S>Z!#Q>_!%ss'!#RA$!$i{->[!#Ojd!x=;k!xWY!v2$=>!&6}5>\!$7;%!#OP]!t`V!%6a$!$9o+>]!%3l:=O6S>^!tp_X!tpYN!tp2!'iZ;>O6S>`!tp_Y!tpYR!tp2a!tp;?O6S>b!#s9M!#Rn0<dO2!yN%!$h+'S>c!#Rb$S>d!#Rohi2X4__x7!s4$Xi2Y4__x!s`%Y!#S3@i2Z4__p!+%\$Z!#9LM!#<^'7O2S>e!#6q$fQ=Ng01ncS>!$nL&>h!#Md+1:f3!#Su-6!$<C,!#Aq'f2O2S>if9O2S>j!#?Z+k!sn'Y!$<{&!$s%'>lQ8cQ1uf!%xk&!+#R%f>!t$%uQ8n!u#':f8!%7j$>m!%Kf$@!sJ:KO2S>n!sJ%B!sJ:!tr$o!$?&$>pfDO!$P|+8!#i^+!u8%!s+P!#U7HX!s+$Y!#UC@!s+$Z!$?%1<>Q1yf[!#Cp%qf[p+02c!$?0,!#UQ1f\fBfafg!$?1@!'m7$C!#TXRi2[!#UG%!{_%[i2\!s7&!{j%\i2]!s7&!&]'$]i2^!s7&!&]'$^i2_!s7%4!%Ut$_i2`!s7&!&]'$`i2a!s7&!%%X$a!s+$!#Uw%!s+$Ji2b2H!#Vs$bi2c3H1!sb%ci2d3H!+%/%di2e2r!sj%ei2f2q!s2%fi2g3H2!sX%gi2h3H!+&<%hi2i3H!+%]%i!sk'j3H!+&:%ji2k2r!s_%ki2l2q!s2%li2m3H!+&p%mi2n3H1!tl%ni2o3H1!$>m$o!tr'p2H!t2%pi2q2r!tK%qi2r2q!s2%ri2s2H!u=%si2t2H!tO%ti2u2H!t6%u!s+$bi2v2H!t-%v!s+$0i2w1!#4M$wi2x2H!$#x$xi2y2H!ux%yi2z2H!u2%z!s+$J!s+$KO!+26/Q8wQ<aQ7WO2S>r!#^I%!|D%Q>r!|E,O2S>seg01o@S>tQ<aQ<eO2S>ueQ2Pp-0g020ES>v!#tY&fO3g020bS>w!#tz,g021fS>x!sL-S>yO4Q!sy%>yO2!&u{,101S>zeQ<geQ:xQ<jQ<u!%,G%<`!#5M%2}!t{&=PQ1=!t{+pB012TS>{!#ud+<`O2S>|!sU&<`!sU,S>}Q!#t~$!#tA%!$/^E;iQ!$[/0!#`I':!$Zb9:!$Zb/o!$Zb~!$Zb&>~!uNB!#L>9!%#K1!#9yA!$XS~!$XS7!$X4D!$V|D!$UlD!$U1J!#Hu%\Q87O3S?0!#?D0?1O!$U+~!$U+S<5Q<7Q<9Q<;!{p'<!{p-?2!#;Zo!$SKJ!$S>9=!$S>+A!$S>R!%&`Z4!~|'wO2S?3Q9iQ<`O1S?4O6!#676VO2S?5!#[+%!vq&?5!#4:-S?6e!#57%<hO2S?7!#62%Q!#6,+iO3Q!#6$/Q!#5{+iO3S?8!#5{'?8!#5{3?9eQ<j!#5{$mQ<t!$+121!%q|&aQ!%ql%?!$$D$S?;!$+C&?<!u3';!$+C,?=!#3H/!#Y8-!#3T-!$%]%!t2$g!t2+>!t2&?!t[&?>!$%S5!sZ$i!sZ+@!#_L/!#EE%?A!#4^%9yQ9{Q9|Q!%ep0Q9~Q9zQ=<Q4[f;!$%c$?B!$%c1!{v3!#Z$19B!#Yc252!$%]1?C!s[38=!#Zf&{Q52!sP+!t&E8=!&;=&3O2S?D!t5-!sc&!t;+!tD5!su0!$xT$@O2S?E!ty-F!sd'F!sm-!$''2S?GO!$'-0!&9cE!#VaU!$&Z49MQ9o!$&Z'9IQ:@O3S?HO3S?I!$%02!$%']9J!$yLG!$$Y~!$$YC9U!&2_^9X!$$m_Y!$$m0!#~[4!#:Q4S?J!#:TK!#:N6!#:E>!#~J,2!%tI$26f4!%_3$?!$D`$!#~:-9=f6O2S?L!&2A2;!#P0&f=O2S?M!s3&!$aP,:f8!#~7\!#;DB!+Qs6?N!$xf/vfq!$U6$q!#}m7FQ26fq!#5m%Q1?O2f9fo!%SrHAS?O!#;V,\!s+$W!#;\W!s\%[!sn-!$QZ&=LQ!#9;'PQ!#}=/!u2$b!#7y'QQ!#}<-?Q!s[&R!#wV$!s6&!#qF,?SQ=S!sN,!#}77!t1$c!t1+U!sR&!$IZ%?V!#9</S?WQ=YQ!sL+XQ!#|o5!sx$d!sx+Y!sR&Z!yH%?Z!#q~0?[Q=`Q!sL+\!#|Z3!su$e!su+!#}'$!#r?-?^Q=dQ!s?&S?_!#|T3!sh$f!sh+!$%_$Q?`!sh,a!vn$!$%x%?b!sb&!#<e'!|`$=kQ=mQ=nQ=oQ=pQ=qQ=rQ=sQ=tQ!#yQ2vQ=xQ=yQ=zQ={Q=|Q=}Q=~Q>0Q!#vr1>2Q>4Q>5Q>6Q>7Q>8Q>9Q>:Q>;Q!#t;0Q>>Q>?Q>@Q>AQ>BQ>CQ>DQ>EQ!#r1$!#qLv!#>`9!#GED!#qO2!+|4&!&R:'!$A5'?DQ>MO3S?!#>[0e!#<W&e!#pv=!&Od;6Q5;!$@P$!s=38!%Bc%!#pEX>T!#9SH!s=9!#noJ?IQ8KQ!#nS-?!+mE[eQ9K!#=HES!#<\]!vI:]!%$K%!#<x]!t$:_!%#s%!#=<]!t$:a!#o[2!#iE&!#Q%~!#Q%J?LQ!#h@14!%d0$?gQ26f6!#=n%h!#h?$>if7!#8U+Q1uf9Q1vf6!&I?%Q5{Q!%#5'<6!&yL%?i!s;-8!#h2$S?jQ!%#_-!&zb$!'9]'!#h2%!s>&!#g?X!#R]m1v!%Uw$1VO2S?kQ1yf!#8c&lf]!s?$!#f|0^fDfcp+01T!#>F'!#[v=!#>&^]!s+$^!s+$_!s+$`!s+$ai2{!#f=%!#bW${i2|!s7&!#c,$|!s+$!#fN/!s+$b!s+$!+gu$d!s+$e!s+$!+sT$g!s+$!+iM$i!sJ-j!s+$k!s+$l!s+$m!s+$!+WM$o!sz-!+t2$!{U%!$w/$s!s+$!+t;$!#d}%!s+$!#dw%!s+$w!s+$!$tH$y!s+$!#d`EeO2S?m!#d`0?m!#d`/?n!#UO'kO2S?o!#UO4l!#UO=lO3S?p!#UO+p!#UO4qeQ<m!#UO$pQ<s!#dL%?!${n$!#dL,?Q!#W80r!}y$TS?s!#V&+?:O2S?!&%b%!sj$!#[]+u!#b#A!#TG@!#b#3Q!#<h=!#T-/!%KR,?v!sP<?E!$/#$?w!sS+x!#<|&!s/+v!s/4!sJ8!$W/A!&9a^:<!#8PD!&7nD!&6SD!&58D!&]p[80!&3m$?y!#=uZj!';'$?z!#?@H!%2>%!$Wt&S?{!#QUD!#4'$!#;$@!#QOOuQ5sf4O2Q:CQ:DQ!&2K$:Gf9!#Pt$:If;O2Q?M!|W&:MO2S?}!#9Gi!#PZ7~!#PZ1mQ6E!#n-+Sfmp,1Ffk!#P>H?S@!&ND-!#dn_S@1!#31M!#n>?f6!#`X$@2Q9zf:!s3&3!#3QM!#I%-4|O3S@4!#3#&@5!sS&@5!#H}7!~F\:<Q:!#CpE!&AQE!#F>U9V!#E<]!%F-<9tQ!,9B`j!s@<!~Z@[!$250@6!''K3!#qOD:A!#qO$@7!#qO0@!#GJb!#3HPf4Q6Q!'%Y':B!%WN,!,VB$!%FH/v!#F$$!'%i+y!'C<%!sG&:E!sG%9!sG16O2S@!+p|$vQ9<!sJ%;!#@-,!#HS$5!#HS$@:Q?!+h=&!#G$H!#4SO!#Fb3fp!#4P-pp,1Ffn!#FA:=!#4?,[!#3s,!#]W^!#4Q';!#rD$?:!#rD$@<Q9iQ?:O1S@=!#rD8dO2S@>!sU&!#a|&:Q@>!#B5/@@!#Cv'nO2S@A!#Cv4o!#Cv=oO3S@B!#Cv'@B!#Cv3@CeQ<p!#Cv$rQ4^!#Cv2?rQ1uQ4]Q!,<}%22CS@D!t<&1Q22!/2_$23CQ1YQ1=!#]k$1S@EO4Q5o!+1<$!{2$TS@FQ!%mW$?tQ?uO2S@G!t'/Q!s~+0Q22!v\$!&2E$5!u=$HO2S@I!#8YjQ@2Q9zQ!#8K0!#8H>!%is'4zO3S@JQ95!#8H'K!sS<>LO3S@!$M^'@Q?w!#EV+@M!s^3@L!'>b,@N!#9G&K!s/4!sA+M!sA3!sr,JQ!#:;,O!sW4N!sW6!tu+!#GM,!sM=B!sV,4}O!#sv3!ts6!$OW,S@P!#G92O!#GGZ!&Y6D!#G'~!#G'+!#<OV:<!#<Oz!#=Q_!#<O<@6!#=Q3!sO9?{Q@8!&TEDS@!#6h$!#;bN!}g86R!#Gt1Q!#Zu$8!#;T38a!#:g$!,E['!$C>$>p!'>#%1uQ?!#RF&:MQ1=O2S@R!&0n8!#:~gS@S!#:{,!#:q8!&S,DS@T!vh$!#;&wQ:xQ4]Q@H!$:7S!%Bc2!&r^SIQ87!#}X&!#B69Q4]!'wG[@Ug023cS@V!#9u'?:Q2@Q@1Q@;!ue/g0252g025]S@W!+&t'2@!#=T%!$K7$!yE&Xg0267S@Y!%<4%@Wg026\S@ZQ1vg027<!sg+!s_'!'TQ%!+7~+@Q1=!s<'!s{$[O<!w9~!w9&8L!w9I@X!w9'S@\!w<G!%]V%!w>+]Q1g!}H&?Qg027^S@^Q1ff0O2S@_O2Q1yQ@_!#\\%@Z!/Ft$@`O!&]B$+01Sf1!$f<21fcO3S@aO!%7F+@aO3S@beQ@b!$f36=\O3S@c!sW+dQ@!si$deQ@dg028H!ts']Q!tn%3O2S@eO2S@f!tq$e!tq$]Q@`O2S@gO2S@h!#3M$!sG2!$R&$O2S@ig028oQ@fQ@h!sL4cf!%8?$3Q1=O1S@jO2S@kO2g029X!sZ$fQ4Qp-0Q@f!u,$!s1%Q@fO3eO3Q@Y!#5l&y!ss0y!s=%g02:>Q<?O1i2}1y!sD$}!sJ&@eQ@e!vD&@eO2Q@gQ@kg02:\!#6k/!s%&:!t-0!s19!%^a&!s{$g02;B!tU+;eQ1:!%dS$O4O2i2~1m!s]$~i301npB0130Q?]Q?!&/8&?]!wn'!s=%O3eQ@`Q@jg02<I!|z&!s%%@ZQ@Z!tc;o!uZ'Zf0O!+=T&3!}%&@[O<OBO<O6f2O4Q@i!#b~a!vU3!#B0151Q:2!#C0'l!sE3!#y/';c!'KR/@m!#B5&!s/+l!s/4!sJ~!#c`:!#CO;!#z#$:5!#zO'9Gf3!$lA-!$kOw!$8+$pQ?HO3S@nQ!'F&M!&R7$!y>%n!%;r$!#z,%!#yDDL!#Ei~!#EiL!#enD!#eOD!#e0-!wHW^!w:T9s!w/+!#Dm0!&2[m!}S;!#x0&Q:SQ?KO2S@o!'\i$yf1Q1:Q@o!#7m'Q9\!&r%+2!&rk$!&q~&v!+3C%5tQ8bQ5~!#ZH'5u!'\{&9<!#ZH%!'D%$@9f<O2S@p!&2p%1v!,ci$Q1yf9Q>nO!$8h~!$8h%!&e>-p!#E^'!#;=%>!'08$f:!#EhJ!&e9-!#g&Si313Hx0pB21!+>7%!$M#&2i322HxpB013!#7_%S@qO8O4O4Q@<Q!#Yi&@@!#V]=@?O1Q!#WL/S@re!#Y@1<nO4S@s!#Yk4q!#Yk=qO3S@t!#Yk+t!#Yk4ueQ<re!&LA/g02<n!sw/!%[6$!sz$O2S@vQ<fQ2bQ@vQ<i!s/'l!s/'o!s/'qQ2cQ@v!$Gz/@wO4S@xeQ@xQ70Q!07p$;=Q1cO2S@yQ1oO2S@zQ@zQ1nQ!s7$p-0f0!sM+p-0f1g02>7S@{!+V&%;?Q1gQ1o!&ex+!%YL$o!%YL/=iQ!%Y,67!%Y,4g!s-&f!%Y,Af1O2f0O2O1f!#>r$331si341kn200112}000121133134i351a!s?%35!s?&2}130!yS$5S@|Q;?!ui%Q;?!ud%!%Yv$O4!&x/+S@}!v~$z!sS7VQ1wO4Q2@O4S@~!sN=e!s{3A0!sS=d!s{-A1!sN&A1!xK$zO1SA2O3SA3O3SA4O3SA5O3SA6g02?<SA!0Fg%Q1EQ!%6C$=Q!%G^$A8!#K:'@Z!tX+1SA9p+028!#AI%A9O2SA:!%`]$!#JigL!#JiB!#MT-!#Lm&!#J{&i364acc!s]$36SA;!$>+M=LQ!%Wt%SA<Q!%BX4!%0~,:O!%=@'A=Q!$DN-A=!$CB%Q4e!s3,!$A''A>Q=S!s>'SA?!$DK2!%X_%SA!-\r%A!$VO0SAAQ=Y!sL,BQ!%B&E!0=Z+SAC!s_&D!#9K$AD!$DF0AEQ=`Q!sL+F!%Az8!t&-=!t&-G!$DS3AHQ=dQ!s?&SAI!$DS/!%Hm%Q=I!sV,JQ=JQ!%AW<?!t<+!sx&KQ!$DRz!$D$9!#PN1Pp+01CO3SALO!%6y,BQALO3SAMeSANQAM!%7dASO!}W$O!si/DQAOO3SAPeSAQQAP!$E>e!$D~O1!#KH<!%7[%DO2SAR!s:1CO2SAS!s:1BO2SAT!#ib&!'q/&>!v?$U!#iy251O3SAV!s=34{O3!$F4$AW!#89,4~O2SAX!to:EO2SAY!tG3ASO3SAZ!sQ1AO2SA[!s:&!%:$'!+KC&Q8F!tK&\!tK4]!tK&!s/,X!s/4!sJ~!#MmY!s+67Q1cf9O2f:!#M{+SA^f:Q>QO4!%;_-:!%;_>!ss-:!ss1!%<?-SA_f3!sS&>P!'s80O4SA`!%;l~Q1!->|$QO1O2SAa!#K1GAaQ5NQ!%bu'O7SAb!#jLC!s=9!$K\J!%f'/Y!%f'5O!uC'[O2SAc!%ex'!%<+6KO3QAaO3SAd!u9'8SAe!#l_Z!w-LRO2SAf!w%If!w%4g!w%~!w%$Y!vJ,>XQAfO3SAh!v?-!&][D!#@`?!uz$=?Q!wc%!%?B-Aj!wA}Ac!t4+k!%dq1!t9:!+4d~!+4dC!ybF!':8'Al!#Zv]!%Ck&!%An/AmQ!%?|_5dQ>`!sd]gQ>b!#vv_!%>g8@O6SAn!#vuD!vT@=D!$o^,KQ=CO3SA!'dK&SAp!w:GAoQ8LO3SAq!sr,=D!%kf&FO2!#^e,SAr!#Z_2!#Zig!$U_$X!s+$Yi374__x!sX$37i385__x1!#OI$8!#[@5B!%l;O!s%/uQ=G!#Z,$!#I9$SAs!$VN5!&U,-!%|F+!#Jr'f3O2SAtf;O2SAu!#GP+vQ1uQ1xQ1yf:!t-+w!t-+f6!sh,4O2SAxf<O2SAy!sh,z!tX'Y!+PQ&!%@R'A{!#K['!s]%|f?!#]%'!%mJ$KO2SA}f:O!$W1&:!%@X$A~!&Xl%B0!sV,;!sB%B1!uX%vQ8r!&Xr%B2!sL0K!#|V$!sy,9O2SB3!sS'!$R#+f>O2SB5!#_f'f>!tp$2AO2SB6!%A3&!$9O&!sS$7fF!s:%B7!%Z6$!s0$J!sN&!sk$=!#RX$B8!sx$!s3&!tQ$:!sH%QB9!'em,B;!s9$8!{-%!tp$<!#_ZU!#_x`!%B\337!s+$8!#`>4!s+$!+TA>b!%7b+fRfY!s90!%Bf5SfZfAfXf@f_ffp+02W!#`x;!%-r5!#`/$!$[+v!$ZV~!$ZV~!$ZV2:Q!#_#Cj!#_#0PQ!#_#62!#_#4bQ!&96'cQ1!&9-=B=!+VS8O2SB>eQ!s&'70Q@zQ@|Q@~QA5!$=n%=PQ1c!u:8f0!$<]%!$=E'B?QA!0|b,Q19!uD$@Q@`p+029!#w$&`O2SB@!#\]%!$#0$36SBA!#TH20fbO3SBB!#SZ&faQBBO3SBCeSBDQBC!#}s7UO3SBE!sZ+cQBEO3SBFeSBGQBF!&PSI!#8sA!#Nz$!+s?+!+vT9AUQ4{O!#Px&O2SB!+s_&B!+t4<!sJw!+tim!%A5D!+r{f!'%9f!+o#D!+S1f!+m_D!+lHB!%BO$!+lH-BI!#Asu!%BW`8`Q8cQ8fQ8hQ8j!+R9%!+iL$8q!#<H%8p!$KR$!+hx~!+hxY!&dx'O2SBJ!&oID+020!#;PN!+hx\!%O_%wO2SBKQ9iQ=PO1SBLO6!#91>B=!+5d3O2SBMeQ!s&'!#7u'A0QA4!#7@'Q1MQ1NQ1:Q?R!#AT%N!#m;'!#m-$6QA:QA;!#eAM=LQ!%A,%SBO!%0X5j!%+r&B!&-n0BP!#k0,B!&-k3BQQ=S!s>'SBR!%0U;k!t-+!%yc%B!&T'%BT!#kB0BUQ=YQ!sL+V!%0U;l!sx+!&/@$SBX!#FR$BX!#k50BYQ=`Q!sL+Z!%0U8m!su+[!#k$3B\Q=dQ!s?&SB]!%0U8n!sh+^!sh%B^!sh,_!vk$!s?%SB`!sb3o!%7'-SBaQ!#k8O!%0:d!#j_$!#izj!%0-BQ!#4n4!#=K-!#=<'!#i['!#g~+[O3SBb!#=\&!$6E&!&J]':1Q!%z?$!#;{%4~O2SB!t#5!#jH&!#h]4!%1A->MO3SBd!st2!%1:&!s/,c!s/4!sJ~!#h[k!%|+$!%|M-!s2+!'q028!%3$%!#hV7>Q!sb0!#hO,f3!'qh%!#@@B!#fd~!#fd4R!%J5-:OQ!+$3$Q8KQ!#f5-B!%3cC!#dg~!#dg$R!tc$!#dY,Bg!#][Y!'ssF!+43,O7SBh!#DRd!#cWf!#D0f!+ot-!v>9!#_NB!#_@8N!#_@0BiO!#_<~!%x#6!#^eDuQ>eQ1yf7!#=_&!#^\-@:Q26f7!#9t':QAtf9!%5w,>A!#^++7!sF$xf:!%6?/Q=G!,/\$6EO2SBj!#]Y'>n!#\w&!#]c$OO2SBk!$ZZ%!sI%A~!%w~$vQ>o!$ZY%!#]?':!#^=$Bl!#]e,!-yY1<O2SBm!&84$uQBm!+qy&BmfD!#\`-!%\n$SBnQ1:f<!s3&o!tj'QBo!+C6-:QBn!xH%!#GH^!#GTT!%x%;!$=W-Tf[p+01U!#[i0Uf\fCfZfBfap+01S!$=aH!%wbY!s+$!%7gG!s+$!#[m~!#[m~!#[mOB=!+2e8O2SBpeQ!s&'!#Ig+1QA3!$qN&QQ!#Z50FQ1KQ?Q!#Z5+7QB@QBAQ!#YH$!#Xr:!$Qt[!#??$!#Xo49B!#Xd,q!sM&!+H>4!sA+!sJ~!sJ/!#A4Q!$n%~!$n%p!+C^D!+C?D!+Bxa!$O>$!+BLI!%%c$!$O>;!%%fe!zm8!$m&-:HQ!+@u,f7Q!+@U$vQ@RQ8gO!$lIyf!+@M6np,1Ffl!$lFI!v%$!%sPf:Q!%BW%!+0O%?QO1!#W>D!+0D1O2SBreQ!s&&SBs!#4X02QBsQ:o!s8%O2O6O6SBt!'w`&2@GSBu!t=&B=Q!$FW$@}QA6O3SBvO3SBweQBwQ4QQ1m!$Fk$BxQBvO2SByQ1zQBxg02AMSBzQ2=g02BTSB{Q7IQ5oQ2bQ2PQ2e!s/7cQ2P!~i'SB|Q2bQ1hQ;=O1g02CiSB}!,@['1SB~!sF-QB}Q7`O1!s90!sG4hO1Q2c!s9'!#3{+SC0g02DnSC1Q2MQ;@Q<[g02F:SC2Q!#m>+VQ!#m>63!#m>4!sX&fb!#m>4O2Q@wO5SC3O7Q!vk$C4dQC4g02FZSC5p,2fxQ2=Q!vO%B|QC0!t_%Q@wp!+6-$!t\%]!t\84!t\5d!td,!t\3SC6Q78!#nu$Q2M!1TU%2M!1\E&fQ2M!1\E$C7!ub$Q2Og02GeSC8Q7XQ2RO1SC9Q2bQ;=Q7?!$p|%!s4+!$L,&!s9-@!s4/33!s404!s40>!s40!t#03!sl1A!s4/4x!s4,bQ7V!yI$=O1O2SC:!s?'d!s/'m!s/&!sA,bQ7h!sZ$!#Dq%!s_$;!t-,7D!t</7E!s40F!s40G!s40H!s4+;!su/J!sK0K!s4,c!s=-M!sK0N!s40O!s40P!s40Q!s40R!s40S!s40TO!|&$!|#$3!s$aSC<Q2bg02HnSC=g02J4!,zW+C;!'3n$C!t7$SC!,|I$gO1SC?Q!'4E2!13'$2!s%~!s%TWO1!s$~1SC@O1SCA!'8:711Q1UO1!'8?7!sY-!'8-71t!s]52!/<X$2QC@!tJ%B!sJ6!#hw%!sB8@!s=833!s=94!s=9>!s=9?!s=9!tA:A!s=84x!s=9y!s=87!t&97!t&97B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=%!'@X-!s$cSCC!t5$bQ<e!s/'h!s/'k!s/'n!s/-cQ<b!#5=$D!sk,EQ2c!$g^%<bO2O1SCFQCDQ2bQ1nQ@zQ;=O2SCGQ;?!s4%QA1Q7h!uZ%!s=00!-0t+!sB3@~Q7`!s=6}!sY/cQCG!#A<-HO9SCIQ:v!#D+%4QQ1ng02K:SCJQ1m!+;S$2SCKQ;?Q!s9,Q!s[$O4SC!$Z/%CKg02LCSCM!#@Y+5o!#@\%!#BC,Q!#B>$C6!#AM'NQ!+<b&8QCLO3dQ5pg02MDSCOQ1df0O1Q1df1O!+:^'df2O1f1!/{p$zQ1cQ@^f3f2O2!s/%!+K0$CP!#J4$!sI,2f1!sI%!$hz$!sc%df3O1!sA$!#rH&CQQCP!sB&4O1!t$$!sB&g02Mbf2!tJ%f0n20!$mZ&12!s-%0i392b2pB0139i3:2b1!s2$:!s+$0SCRQ!uM4CQpB1139!s+$:!s+$0SCSf!#Bm$NQ22Q2MO1SCT!$0[&MO!%&N&@^!sK%!uO$Q1fQCTO2O3d!%1M%KSCU!1|}+Q91QBxQBv!s+$!#Ih&!$58$m!$580!$4g%!#EB15!#EB4eQ!#EJ'!#EB2!$580CVf0O3i3;1l!v&$;SCWf1QBz!yG7NO7f0O6ON!-F^+1ug02NFSCXQCVg02OKSCYQCIO1SCZ!xz%uQ!1nh&Q!1nc$2POSC[g02QWQ;@g02R_O2SC\QCZO2O2Q2eO3SC]!vj$gQ1{!y9%SC^!+A2%!0=c%SC_!#Pp,0!tY%SbSC`!$rz%4QCVQCIO4!-HH:mQ!#Gu$4Q2OO5SCa!-HK'0!+>[%!uJ$TfSCb!uJ&!2'N%2UhSCdQCV!se$g02VoSCe!sJ&fO3!-Hl%!#cs&!-F,$!vT/QCX!xQ&n!xQ1f!xQ86!xQ5f!xY,!xQBgQ!wQ0!vx+!vo'20!vo'h!vo2Q!vj+5QCg!vj@n!-L4$25!vj&i!vj5gQ!v]%QCdQCg!s|&!vK9!-MWN20!tI&7!tI&j!-MZ-S!-MA%SCk!-MD527Q!-MD1!1pm2f!-SC,O!-MPS28!$GX,C!/,Q/C!/,Q2C!/,Q@C!/,Q>2!|1&n!#5j&!x1%!vq%O2O2SCoO!-MV40!zK220!'TWC!&gN,!zg78!zg5h!s-&g!zgDp!zg=CnO3SCq!z^<7QCp!z^5!xy-!zD+p!zD/p!sb&!zD3!v301!}X1:!uo89!uo5i!uw,!uoBrQCZf1!uo5!xM+!#<,'s!ux<8QCr!}X?21!|5&8!{v&t!|5/!v:%r!v:/r!s|&!v:1!}PP4!tA&;!tA&uQ!}<9;!}<3!1sn2fk!}<`<!}</!-di/C!-di2C!-di@C!-di>26!}<%x!}<=y!}<8!z%+3!z%1;!z%8;!z%5k!s-&j!z%DzQCZf3!z%51{f!u4$QCxO3SC{!y~<;!ty&4!ty0AC!ty8<!ty5l!u%,!tyB|!~/6u!zs+!+Tn&C|!zs/|!tq%!zs3!uc57!%9`$!w}$7!|l'}!ul<<!ul&5!ul1G!ul8=!ul5m!ut,!ulB~!}{@5!|`&<!|`%D0!v-+5!v-'~!v-/~!sS%!v-0!}yP8!t?&?!t?&1!}y:?!}y3!1y#2fo!}y`@!}y-D2!}y/D3!}y2!s72!}y3D2!}y?:f!-ba=SD4!}v8!yr29!yr-9!yr&D5!yr<?!yr&8!#<kC@!#<k@@!z65p!s-&o!z6CD6!z65D1!yt+8!yt&D6!yt-D6!u5%!yt1!uQ/@!uQ&9!uQDA!uQAA!uQ5q!uY,!uQB7!|a@9!{H&@!{H&8!uk+9!uk'7!uk/7!sS%!uk-!|_P<!t=&C!t=&9!|_:C!|_3t!|_3s!|_`D!|_/:!|_0;!|_3;!|_A:!|_?>!|_A<!#;W8!yW'B!yW&;!yWDC!yWAC!yW5s!s-&r!yWD=!|&69!y=+<Q!+j6,2<!txDD!txAD!tx5t!u$,!txB>!zh/>!y^%!zh0!zS9=!zS&D!zS&?!uS+=Q22!#sf$D@!zX&D!yl&!$M<'u!$:F'w!z`1t!z`1SDA!tV&SDB!%[g'!vt0!tG2!vt+=!vtDE!vtAE!vt5u!v|,!vtBCQC9!vt+C!uz%C>O3SDD!vwB>!vw&E!vw&E!uV+>Q!vo+E!vo3v!$Qi&DF!$X-$DG!vu+4CO2SDHO3SDI!tK&!|j%ef0O1QDBg02X2SDJQ1cQD!,c@$!tj9?!tj&!/pV$SDK!tj+?!tj,F!$i#'!xC'v!xC3L!tU+012Tf0QDFQ9iQDFO1SDMO6!xP1!ux=DFO1Q!uP%N!vu'CRQ!#_Z'SQD@!#_R&RO!#_R1S!#_R'D@!#_R/!#=,&!#|A$R!#|A,RO2dO3QD@O!$8B$gQD@Q1g!vM;A!vM&H!vM&O!u?+A!#7['H!#7[-fy!x5+PO1SDQ!vb,x!vb/SDRO3SDS!uj&i3<1bpB013<SDT!#Wj%!vd2!te-@!te&G!te&U!te+@Q2S!tf&G!tf0x!tf&!xD/w!xD3!/M'$O4g02XNSDW!#;$L!/k~%2!/k~$SDX!#;$9!/k:3{!tc3z!#;$_!/k:-DY!#;$/Z!#;$2Z!#;$@Y!#;$>!/k:?SD[!#;$2fAQDW!vdDB!vd&!~C%SD\!xF+B!#]l+!vu7I!vu3z!vu04H!vi,!0'SPB!0'S1BQ2!/xg$!wG;!/IX,SD]!wG0^!w6/!sr%\O2Q!s>7!0&2%!wU/]!wU61{fD!#HF,D!w[A_!w['QDSQ:x!#4Q0!~8-Q2SQ!}P+!w2+!s9$!~O5Q1=fy!t-%`O1SDaQDRO3O3SDb!w4UAO9SDc!v'0A!w7CI!w7/d!w70e!vw2A!w7&!s>6!w76d!w79C!w7-C!w7;SDfO2SDgO2SDhf0Q:xQDbQDgg02XhSDiQ8tQ1k!vn+DQO2!s3,aO2QDR!s%$iQ1g!sR%!t2%SDj!sN'O1!s0-DQQDaQ4QQ1gQD!2q-%!sE,O2!sp$c!}x$!u^$DPQD`!#9N%1!'L[%Q2!u/$k!$|G2GfyO3SDl!#9t&fxQDlO3SDmeQDm!%Q`AJO2SDnO3SDo!sf+zQDoO3SDpeQDp!$J\X!u-$!,K}\:A!%CL+!,L''87Q5KO3!$Y;'!$DcF!tV&1!$Wj&!,Kp&!$Wj+!s8$Q1!2`d$!yB%!$Ca'f0p+01Fp!,L#2!$Be`8O8Q4QQ8tQDRO2O8!z;$cQDfg02YE!}ENp+02AfAQ2dQ5pfuf9O>g02Z_SDq!|G,1Q2`eSDrO2SDs!#F=/A!#F=CI!}d+SDt!#F@7I!#F@4y!s-&x!#F@Ag02[=SDuQC<QDr!#8]&!wZ$Dt!tE%1SDvf=QDr!&/D%gQDvO2!,>P%gQDsQDvO3Q!ue+BQ29!ue%wO2SDx!ue0B!ue9Dn!uY+y!uY8J!uY5z!ua,!uY@Q!uT&w!uT1y!uT+zf>QDw!uT,z!uT/xQDz!uT/CQ2;!uT%{O2SD|!uT0C!x;DK!#KR@KO2SD}!u`3{!uh,!u`H{!u`1}!,NP,1SD~f?QD{!ue,~!ue/|QD~O3Q!,@f,fD!,@c$E0!#9U=!2_M-E!+H@,E2O1SE3!#9@1D!,@p$E4QE3O3SE5!sD3^O2SE6!#9a1E!t'$7O1O3SE8!#BO0o!#9a%F!#9a4SE9O2SE:O2!#IA%2!#Mh'!wc3L!wc,1=O2SE;O1SE<!tf$zQ1gf!uy?M!uy/!%f>+O!+D,$13<SE>!#9W2E;QE2Q!#9C4Jf|O3SE!0KV+{QE?O3SE@eSEAQE@!#9FAMO2O3SE!%7L+}QEBO3SECeSEDQEC!&9wG!#7\%!#974!-<CJ?0!%Y%,ZQ!-vq2!s/%YQ8L!{0$!%Y[$!#9MM!s+$!-<o69e!wC$!s1$!-<p'Q!%~]$!#JT+!wg'!#9c/!s+$!-<w%U!#8@%!-<w\O8SEEQE0f2O6Q:xQE5QE:!zE&E<QE>QEEQE4f1!sE&8QE9!zd1!~|0L!,Wi/EFO1!zY3!|<-=!z:/!z74FQE7QDkQ!yd%!y&S!#?8[!-BD$!,]y'!xy'!xp%!#?8^^!v7,Q1Yf0!xa&!#P2-!#?:32U!vL'O!,d?YO8QE6!#T1$`Q2ff>f1g02\Af1Q2d!#>P%0O5O2i3=2Hr!wR$!$s+$0!%ei$i3>3A1!tL$3>i3?3A1!z%$3?i3@3A1!&&X$@O4O4SEG!sZ'A3Hms!s@$!'QW$K!s2%i3B4__rc!s4$B!t;$Ai3C4Hinv!s4$C!&=<$n211100001012!s/$0!#_X$Ki3D3Hf!tv%D!sSEE2HR!sR$E!sRC!s+$2!sL'0!sL-123000i3F1e!u-$Fi3G5Hacc!uW%Gi3H4Hac!uK%Hi3I4Hsok!s4$Ii3J3Hfb!s3$Ji3K3Hv!s3%Ki3L5Hpin!sk%Li3M4Hsc!vl%Mi3N3Hs!sx%Ni3O2E!$=J$O!#]d$uQ6~O1!,g},!/P3%!,V6,!,VH'!/N@4!/Mw,5oQ7[Q!/M@/EHQ!/M@+EIO3SEJO3SEKO3SELO3SEMO3SENQ!/M;<83Q84Q!/?9`!#62,!#82'!$mj9!%0;'!/>~0E!&\z&!%0p+VQ!/=x+EP!sE&!s/,O!s/4!sJ~Q!&]9+EQ!#Ad+!s$7!%H5M!%Dz:N!$kjAYQ5N!%eC,ERO7SES!%'3d!%H_f!$n3:!/9~;8R!&\%%SE!'QQD!,KUe!,K6,!/5s4!%HOw!|7A1uQ6OQ1yf2f5O2SEUO2SEVQ5xQ;jQ!,J5&Q1!%$X&5!0{u1SEW!,JN%;l!sL%f8Q;mO2SEXQ1yQ;mQ>oO!&>dx!%Hs;!%Hm0!#RB+!%HX,!-W<+p!-skR!'m~YO:Q8|eQ!//,2EM!-0@0aQELQ!/-B'93Q!/,;rQ5rQ66!vAC!-w0/!vA~!vA0Q9bQ9fQ9gO=Q9hQ9jO6Q9keQ!-Y:2EKQ!-3~1EJ!-3~2EIQ!,|;-!#:H+!v{&!,|'$2uQ:WO!1/I$!,{{0=9p!+DF&Q4d!'eg,@!{21!'fl?!+K?$!s`'_!'fW/`!sn2!wu/!tK$!+Ht$Q4i!s[-L!s[3!%Em%Q!#FGD!#4=8!+<a9:YO6!$~%C!+:V+!sl;]O6!#5,O!,sY0!+0_&Q:`Q:b!s5+!#3+?!,sS/9!+Zv$9!{E'f!|V$n!,sP/!%3?^!&hU'dQ!,z}I!'yAT!&ZID8=!&wG+!#>g+!xr+!,ab[5MQ:Z!'NL\V!s~<c!s@<e!%+LF!-bC%{!0xl+EYO7!%}2F!%Bhq!,{v$!#=Pc!%^s<B!+:?IuQ5sQ!,H_$uf6Q1uf7!,Pg%vf1!15x%!#Uy$uQ@9f:O2Q@p!s3&!-r'-!#TQ$f5f6!#TH0ZO2Q1yQEZ!&suJ!#=PB!+7`E!#:;'=Q;oQ<>!#:93!,Jf0!#:#9!&UD_!~B/O3O6Q2uQ:nO1!,~a2EHO4eQ!,~Q2Q!,~L9ENO3O4SE[eQE[Q!,~G$!,~7'EHQ:uO3SE\!,}E5E\O4SE]eQE]Q!,tj';HQ!,qK-!,b/1!,G3]!#DfA!#ME4!,`W+E^!#L$&!&Nj'O3O3SE_!#Kdd5cQ!#K7$`!#K7d!#45=!#JK<!,_`$Ea!t'[!,a:;;|!,_3&Eb!t'[!,`e;;~!,_3&Ec!t'Z!,`8?!&53$SEd!t'+!,_P~!,_P/B!+I=Luf6Q!#LP$e!,_c%9Q1uQ<4!#L;&fQ?iQ!'^W%I!sA$:!'^H$SEgQ!,^:~!,^:-!#5[+!+F=1!#@f&;O2!#LC7;!#LC-!%ms,!#HrCU!#5S,!#5qT!,^C6!,Z=1!%eQ-!#46I<C!xB5!#ACD9B!'9d,Eh!#46&!s/\!%H{8!#B;g!,|wh!&Ai~c!#5xT5hQ!#BlJ!#5w=k!&@x^!&EaG!sd:jQ>^!sd-<GO!#Z@l!#4pAi3P4__p7pB013P!{bH!'Yi$5!,&v0f:Q1uf;Q1uf<Q1vf4!#D/-!,'%$=HQ1yQ1Y!&r&%!,`m/!s+M!#CkapB113P!#Cq6QBJ!#Ct3;!#s?-!%{}[!#5>b!,Od%!,L5%Q!,JB%!,Hb&Q<gQ!,C`$<xQ<yQ=KQ=MQ=RQ=TQ=XQ=ZQ=_Q=aQ=cQ=eQ=gQ!+}=$!+|k%!+#i~!+#i~!+#iY!&a]<!{R:!#8?9!%uW'!&`t'@JQ!+qS0Ei!#7w&i!#7w-!#7k'!+p<D!+o=D!+m5D!#Xr9>[O6SE!&TU[k!&MrA?!#kr1!#6XE!+n+[8W!s@;>\!&R\`!'K4?!+jj`!+#u>!+iz2!t$Q!+#u>AnO!+#u>O!%q&~!#Gd6!#9jM!s%'>fQ>kQ>l!#`5+!#9h$yf9f8O2SEl!',5+|f7!#d5$8d!-9#$Q1uf?!#Vv%!/b7%!+hd+6!/5m&Bk!+h6$Em!+h]+!sC+A!-$W%En!&NF+!sC+8r!sC&of!,]o%!%q{%!+N3+Ep!#;:U!#;@H!+hyS!#;R+!#Ih9cO2Q!+i&N+02X!#Iu@H!#;],!%pK~!%pK~!%pK~!%pK04Q>seQ>ueQ!+dY<!+d5$>|Q>}Q!+aJu!}B9!#YIO!#Y&f!#XGD!#WdD!#W%D!#VF,!+`j~!+`j/B!#VFK!#V<$!#V''EgQ!+``~!+``-!#35$!#3/==!#Uq9=!#Uq/2!#UqR!#ddZ4Q?3Q?4O6Q?6eQ?7eQ!+_+6?<Q!+^AI??Q!+]=NQ!+]6I!+[M+F!s/,!+ZU3!+T@`Q?NQ!+P@~!+P@%?PQ?SQ?TQ?WQ?XQ?[Q?\Q?^Q?_Q?aQ!+L-$!+K{~!+K{~!+K{~!+K{&!#KA_AVQ!+Kv0E!%~I&Eq!#KA7!&?,-!,=n-;!,=n@!&?|'>P!,=n-8f8Q!,=Z&!#LAd!+J{D!#K}^!+KEF!#K-<!#L6G!$9I+!,3;-!#H$~!#H$5!ytM>f!&:8/?gQ:LO2Q!,2/+!sB'Yf6!#Gv$!$IE%3!#HQ1Bj!#H/$>Q!#HR,>m!'Na,8!#GW0EmfA!s82n!1K+$!s8-of!+J?$!#G^~!#G^R!+IX62eO2Q?kQ!+IN++02e!$4P7!+I[$fip+01Tp+02Z!#\@'!#;X1!1wh$!#GT~B212{!s+$!+IL~!+IL~!+IL:?neQ?oeQ!+Gm<!+GF$?tQ!+G$~!+G$%!+Ef5x!#8#2!+Fq'4{!s/&52Q@4!#8#,!sX<8=!sO&!#8N%r!#8N&r!sY?!t<+!+$2$!sd+s!sd's!#nHC!+BnZQ?~Q!+@#mEtQ@;!'WY,@@eQ@AeQ!+0b<!+/h$@GQ!+//~!+//8!++p+N!s/4O!sJ<!x0+!+/&+!++d-!xB+|O3SEu!yK5!t%5!sx551Q!sa%!xw&!+Md&!s/+!skJ!tn+!+0r$!sv+w!sv'wQ!+-2K!+$bTQ@SQ!'}V~!'}V+@UQ!'{13!zI$Q@]Q!'_-3@reQ@seQ!']J6Q!'\C+!&ya%}QA6Q!'W#1!'Vt,!'Vg&!&h_$!#G#LA<QA>QA?QAAQABQAEQAFQAHQAIQ!'Po'!'PH~!'PH8!&d6p!#H59Q!#A9:!}S/!#H5+!'M3&!'O,'!&dE'!&d7'@JQ!'N14E!#8#3!'M^%FO2!}^'!&e-'RO3!t+'!&dJ3@LQ!'Mj4E!-n+&!s/,x!s/4!sJ~Q!&J#R!'KuD!&bdD!'HYD!&aJD!'F+D!#p99AjO6SEz!#JTYA!#p9AAcQ5N!-0'+SE{!$&}~!$&}e!'E;<Am!,_K`5dQ>^O7SE|!sg[gQ>`O7SE!-sf[jQ>bO7SE~!sg+!'BT~!'BT&pB013!$&`$8!#:m4!s+$B!#4wMAsQAvQAwQAzQA{!#Nd-QA|Q1yf<f;O2SF0O2QB0QB2Q!'>z$!'>p$B6!#NB+B7fEO2SF1!s3&GO2SF!s@'IO2SF3Q!'=l~!'=lj!$[}0!'=T~!'=T$K!xv$!#Nvv!#N^~!#N^~!#N^2:Q!';gF!';>C!&`/F!$q:X!$o?'!11N>!'9x/F4!sX&!s/+!$p44!sJw!$pim!$ou~!$ouN!$o:~!$o:7!'8e4!$o:~!$o:9!$n~-!$n^1EX!$#1$Q;m!%/{$!$n\~!$n\[!$I?:!$n\~QBKQBLO6Q!'7HL!'7=eBOQBQQBRQBUQBVQBYQBZQB\QB]QB_Q!'3-$!'2l~!'2l~!'2lJ!#Mh]Z!#LY2>LQ!'1f2F5!sf4!#NG3!#MJ+!#oq,!'3O4F!0v~&!s/,5!s/4!sJ~Q!'2Yd!'sr$P!'2B5!'t1$!#qc,!'sD,58!'sD2!#NJd!'0nf!'/uD!#N-D!'/NE!#q~<!#M{~!#M{O!#LZD!#L;D!#Kt,!'/0:O!#Kt~!#Ktc!'/@49!%VT&!'fT+Q!'f?-7Q!'f'+!#tN+!$m:$!#tN7QA|Q1vf<!,>n&1uf@QF0!#tV'Bl!'fd$vQB1!'/82<Q1O!'eQ+B3!+by%!sF/K!+w2$!s7&;!/Q6$!sM%F1QF2QF3Q1uQ!'dX$!'dH+!'-ln!#={T!#MWY!#uH'dO2!'/?++02d!#uD8!'/L,fhp+0!#>\$Y!#>\;!#M`~!#M`,!'/S~!'/S~!'/S@!'-u-!&xz&Q!&xV%!&xC&!&Tl2!&x9:5oQ!&x90F7QC0Q!&ui+F8dQF8Q!&ud3!sN%!&ud0!&tp1!&tV+Q!&tQ%MO1SF9QC<QC>QC?QCCQCEQ!&_Y$CHO9SF:QE\!#CO%4QQ!&]s3!sF$O4SF!}?$zQCKQ!&]n1!u6&!&]R-F;!&]R$Q!&Yh8!&X;6!sl'!&X;6QCXQCVQCYQF:O1SF<!&X17QC[QC\QF!#3#$2eO3SF=Q!&WU3Q!&WP0F:!&@{2!&W66QCb!tJ&>O!&={&!&W+$QCe!s@&?!&W#ICgQ!u80F=Q!&UYB!ts5!&U?7!tk-!&U?%!tc:!&69D!&T}0N!&T}&F@O4Q!&R3BCp!uW5!&PRA!uW5!&PR7!uW-!&PR%!uW4!tR'rQF<!&OC,F=Q!&O+B!tR5!&Nj7!tR-!&Nj%!tR2!v{FuQ!vg%!&K^;CzQF<!&JO,F=Q!&J;?C|!u56!&I+7!u5-!&I+%!u53!t@,!&Hg>C~!t@5!&G>8!t@-!&G>%!t@0!vMED1!vM%!&D5<F=Q!&Cp?D6!t{6!&BE7!t{,!&BE&!t{1!&BE0D7!s~6!&@X7!s~-!&@X%!s~-!uyF9!uy&!&=OCD=!ta6!&;|4D>!ta/!&:Q%!ta0!sf/!&8n-CTQ!&9G+FA!&9GJDCQF!&7t$!&7d8!&4P/CTQ!&6e7FAQ!&6`:!&6F/CTQ!&5v7!&5n@CTQ!&5Y,U!%j^%C7QCT!&4Z'CTQ!&2|$N!&2|3!&2b0NQ!&2&'Q!&1}CDX!xM&!&-tN!&-Z0N!&-Z+!&',MN!&',,Dhf0Q!%_/&p!%_$3p!%^x,p!%^pGp!%^iGp!%^cg!tl$F!s+$G!s+$H!s+$I!s+$J!s+$!u>%L!s+$M!s+$Np!%]q'n10213<12001021113F111!1}8$3<!u~$0i3Q3K2!#Nb$Qi3R3K25!s3$R!tf+0!u49i3S3K2!zI$3S!u;7!sS1T3K2!%hk$T!sSEU3K2!x]$3U!%btDV3K2!%`_$V!sSEW3K2!+9[$W!tUEX3K19!sS$X!sSEY2K!sR%Y!sREZ2K!uU%Z!sR=i3[3HK'!ws$[i3\2H!%cH$\i3]4H!3;c%3]i3^1!s?%^i3_3!s>'_i3`3_H!xG%`i3a2Bc!s2$a!vBEb2L!sR%b!u@Ec2C!sR%c!sREd3_H6!sS$d!tSEe3_H!zH%e!t$Ef3_H!zH%f!t$Eg3_H!zH%g!sSEh3_H!wq%h!tUEi3_H!zH%i!sSEj3_H!zH%j!tUEk2_H!sR$k!yG?l3HM!yG%li3m2Ms!sY$mi3n2MF!s2$n!se+!~4<o2MS!sR$o!sR?2135i3p3ShO!sS$pi3q3ShC!s3$q!t4Er3Sh!t5%r!vI?!t5%s5Cle!%lJ%si3t3H1!wZ%ti3u3H1!x<%ui3v3H!+Dq%vi3w2Hi!s2$wi3x2HM!s2$xi3y2H!#7G$yi3z4reg!vE%zi3{2SV!s2${i3|2bt!s2$|i3}3nx!s3%}i3~2t!&Gz$~i402wkpB0140i413cn!sK$4!%X|$~!s+$4i424FpI!u3$42i433FpI!s3$3i444Fps1!s4$4i454FpF!sO%5i463FpF!s3$6i474FpS!sA%7i483FpS!s3$8o").
Qed.

(** the loop: from symbol i to codes, count = itm_count_k lens lo codes at +0x1e0 *)
Lemma cl_loop : forall n i m wk tb nxt bt SV regs,
  n = Z.to_nat (codes - i) ->
  KC regs -> IM m (itm_count_k lens lo i) wk tb nxt bt SV -> SVin SV -> 0 <= i < codes ->
  getr regs 10 = zw (S + 168 + (lo + i) * 2) -> getr regs 13 = zw (S + 168 + (lo + i) * 2) -> getr regs 12 = zw (codes - i) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x170)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m' s6a_rom)
   /\ KC R /\ IM m' (itm_count_k lens lo codes) wk tb nxt bt SV
   /\ (forall r, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  induction n as [|n IH]; intros i m wk tb nxt bt SV regs En HK HM HSV Hi H10 H13 H12; [lia|].
  destruct (blk_CLT i m _ wk tb nxt bt SV regs HK HM Hi H10 H13 H12) as (R1 & m1 & Hms1 & Em1 & HK1 & A10 & A13 & A12 & Hfr1).
  pose proof (itm_count_k_bound lens lo i ltac:(lia) (arr_get lens (lo + i))) as Hcb.
  assert (Ecnt : itm_count_k lens lo (i + 1) =
                 arr_set (itm_count_k lens lo i) (arr_get lens (lo + i)) (arr_get (itm_count_k lens lo i) (arr_get lens (lo + i)) + 1)).
  { rewrite itm_count_k_step by lia. cbv zeta. rewrite wrap16_id by lia. reflexivity. }
  assert (HM1 : IM m1 (itm_count_k lens lo (i + 1)) wk tb nxt bt SV).
  { rewrite Em1, Ecnt. apply (ITM_cnt_store B); [exact HM | | lia | exact HSV].
    pose proof (Hblens (lo + i) ltac:(lia)). pose proof (Hl15 i ltac:(lia)). lia. }
  destruct (Z.eqb_spec (codes - i) 1) as [E1|E1].
  - exists R1, m1. split; [exact Hms1|]. split; [exact HK1|].
    split; [replace (itm_count_k lens lo codes) with (itm_count_k lens lo (i + 1)) by (f_equal; lia); exact HM1|].
    intros r Hr. apply Hfr1. exact Hr.
  - destruct (IH (i + 1) m1 wk tb nxt bt SV R1 ltac:(lia) HK1 HM1 HSV ltac:(lia) A10 A13 A12)
      as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(** CL0: +0x15c, codes = 0 goes straight to +0x1e0; else a0 = a3 = lens + 2 lo, a2 = codes *)
Lemma blk_CL0 : forall m regs,
  KC regs ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m s6a_rom)
              (mkst R (if codes =? 0 then ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0x170)) : word)) m s6a_rom)
   /\ KC R /\ (codes <> 0 -> getr R 10 = zw (S + 168 + (lo + 0) * 2) /\ getr R 13 = zw (S + 168 + (lo + 0) * 2)
                             /\ getr R 12 = zw (codes - 0))
   /\ (forall r, reg_in r [10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m regs HK. pose proof HK as HK'. kcb_destr HK.
  destruct (Z.eqb_spec codes 0) as [E0|E0];
    [ symexF s6a_segs itC1 10%nat [true] NoReads [(25, EVar 32%nat); (22, EVar 33%nat)]
        [(32%nat, 2^9); (33%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC1 10%nat [false] NoReads [(25, EVar 32%nat); (22, EVar 33%nat)]
        [(32%nat, 2^9); (33%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CL0-LEFT" G end.
  all: exists R; split; [exact Hms|].
  all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [intros Hc; first [lia |
         split; [symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; first [lia | brc | mlia]|];
         split; [symex_reg HR (13%bv : reg) as A13; rewrite A13; f_equal; first [lia | brc | mlia]|];
         symex_reg HR (12%bv : reg) as A12; rewrite A12; f_equal; first [lia | brc | mlia]]|].
  all: fr_weak Hfr.
Qed.

(** the count phase: +0x15c -> +0x1e0 with count = itm_count_k lens lo codes *)
Lemma count_phase : forall m wk tb nxt bt SV regs,
  KC regs -> IM m (itm_count_k lens lo 0) wk tb nxt bt SV -> SVin SV ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m' s6a_rom)
   /\ KC R /\ IM m' (itm_count_k lens lo codes) wk tb nxt bt SV
   /\ (forall r, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m wk tb nxt bt SV regs HK HM HSV.
  destruct (blk_CL0 m regs HK) as (R1 & Hms1 & HK1 & Aregs & Hfr1).
  destruct (Z.eqb_spec codes 0) as [E0|E0]; [| destruct (Aregs E0) as (A10 & A13 & A12)].
  - exists R1, m. split; [exact Hms1|]. split; [exact HK1|].
    split; [replace (itm_count_k lens lo codes) with (itm_count_k lens lo 0) by (f_equal; lia); exact HM|].
    intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
  - destruct (cl_loop (Z.to_nat (codes - 0)) 0 m wk tb nxt bt SV R1 eq_refl HK1 HM HSV ltac:(lia) A10 A13 A12)
      as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

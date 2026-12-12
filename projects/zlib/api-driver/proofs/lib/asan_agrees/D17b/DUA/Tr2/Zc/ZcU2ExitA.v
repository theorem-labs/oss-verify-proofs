(* reloc14 6aa28de7cd35c070744546f6f50d309c *)
(* unit-d            (ZC on ASan, W5): uncompress2's exit and result on the dsl ASan image (S = s7, FA = s1, len = s2,
   left = s11, the output pointer s4, sourceLen's shadow in s6, destLen in s3 with its shadow in s5):
   - u2_exit_dst (+0x428, s4 <> buf): *sourceLen -= len + avail_in, *destLen = total_out, s2 = err, inflateEnd(S);
   - u2_exit_buf (+0x428, s4 = buf): *sourceLen -= len + avail_in, left := 1 when total_out <> 0 and
     err = Z_BUF_ERROR, s2 = err, inflateEnd(S);
   - u2_rc (+0x48c .. +0x214): ZcU2LoopA2.u2_rcZ into a0. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcC2EntA2 ZcU2EpiA ZcU2LoopA1 ZcU2LoopA2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZcU2ExitA () := KReplay.lz_vm "#$@{C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C8!wDT8PropExec4getrK!w=D1!w=>Z!vp/!tj-4True01C!t'@4BvWf!yUV2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=po!s}=2le!sB<6modulo!vR@1C;!|BUD17b3DUA3Tr27LayoutA:HIGHMEM_LO!y983and00!u>>t!yp9or00!trk8amem_rng!xXY6MemRel4cellC<!taa3D6A6Segs6a8s6a_segsK!~J;3nat!{D4!sE2!{GB;bv_unsignedC!wf8notK!#3sB2!#6``3rngK!#3F:1!#5A;:comparison!#6w-!sL>2!y~<7div_mo!}A>mul!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!uN4!ut%!~k=>pow!u1$nonnegI!#6%<!}[=:pow!sf&!wM<4list02I4!sj&9micr!uI$:ZM!s1';!t#%!yW$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#9jA!t_L2!u\N2!s{K5!sOK7!tLN1!xJB!}_=!sF%!x>76VarMap1t!vO8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F7!sJF4K!uHL1!{Q>5PExpr!sI8!st13Op2!y9?!us$!t8F2!sIE3!sIE5!v@F5!uJI3!sMI5!tcE!w}G6!sJF3!z@<8B!sJ&!sH6!~5-CZ!sT$Checker_sou!zu?bool!#<N=!sF%1!t@A=!t@0!sR6!}e&4f!|P5!#9z$5False!#K--!#Mw50!#@{@5bv_eq!#@u76eq_!tI;2ex00I!#@p_7mstepsF!#L|amkst!#E8m7s6a_rom!syc2Zc:ZcU2LoopA29pcz_u2ier!#GuX9!#MO$Tac6reg_in!z9B!#C[<3sub!#II_9!s7$_out!|,=prod!|,?!sF$!#5o,5Lists7ListDef6Forall02I!tvY!vJ%8sidecond00C!snac_denot!x$c3mkEC!v1;3app!y1dNoVals!smc2F0!uadF0'K!x'i5K!#Vhb4expr0:!snj2!snj1!v>j1K!#]j?5Instr;branch_!sX$2!tHj3!sn`6region!u~[!vn43!#5'_<cell_read_at!#;S78!#;S$_r!#\1<of_na!#Q,<9mod_small!#>&5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!uv9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#9~;3nat!#?D`3rdn!#cqded!#[tC1!#hi:?!s<26BvBase=bytes_le_to_Z!#X9<add_0_!#E469SatDivModCZ_mod!#WS%!s,&!sWCdiv!sW1!#=cB1!#<s_9scs!#<th=!t^%_o!|m$!#_H73and!t~[!t7,7pins_okI!#56h0!zEevv!uJc8vb_go!#?Je8f!soj7rg!so$I!#:&f!#DW`7flat_ok!#Cj<snd!t0`6sok!t/@fst!#3NJ>Riscv!sE+8store_ok!#:}<to_na!}6d>symex_!t='!#Pk2Peano2l!#e054Znat5Nat2Z6inj_le!#8kA7!#<5%!zjd!yy&!zjW!#RM,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs_ok!sla8run_accs!#S6p5u2E_C!x$c4RVal!skc;entry_state!}0<6length!vja<!|%$F!#\j$!#H'_9sym!u$%!#H-k4!#6``s!vd$00K!slg1I!v;j!#8?`3run!#9$`reg!}9]!v3+_reg!#<7dchanged!sndsr_pins!uJ`5sr_i!#;rainv!vyc4s_pc!sh`9mem!#F6^!v-+_log!#L7U7CatExec6wbytes!#K'RZ_to_le_!sc$!$#t9x01!#S7;tra!xxb6sr_ge!v\[!#U3$@cell_write_other!#:Je6ZcKitA:zc_!t+%s!wd^D!#94$_!w50!ui`:in_frang!snb=!yN%_inside!uYWStoreOk<!so&grow!#>jq:!#jz$exit!t#q8pcz_iend".
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(*               speed (            , statements unchanged): E1.SymEx2F.symexF word for word, but each of its six assert
   branches is left OPEN (idtac) and closed afterwards by one sentence per branch (sxF_* below = the branch tactics word
   for word), last goal first: `symexF_open .. . 6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.`
   (the open-assert split of                      ; no engine change). *)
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
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_sok_pre :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sxF_sok_one := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_acc_pre := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.

Local Tactic Notation "regs_out" ident(H) int_or_var(k) :=
  do k (split; [lazymatch goal with |- getr _ ?r = _ =>
                   let A := fresh "A" in symex_reg H (r : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | f_equal; repeat match goal with
                                           | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
                                           | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
                                           end; lia
                         | apply bv_eq; vm_compute; reflexivity
                         | match goal with |- ?G => idtac "REG-U2EXIT" r G end; fail ]
                 end|]).
Local Ltac keep_out H := first [exact H | intros q Hq; apply H; eapply reg_in_sub; [| exact Hq]; reflexivity].
(* left == -avail_out (mod 2^64) from left + avail_out = 0 (mod 2^64) *)
Local Ltac rc_lf_close :=
  match goal with
  | E : (?l + ?a) mod 2 ^ 64 = 0 |- ?l = (0 - ?a) mod 2 ^ 64 =>
      let DM := fresh "DM" in let Q := fresh "Q" in
      pose proof (Z.div_mod (l + a) (2 ^ 64) ltac:(lia)) as DM; rewrite E, Z.add_0_r in DM;
      assert (Q : (l + a) / 2 ^ 64 = 0 \/ (l + a) / 2 ^ 64 = 1) by (Z.div_mod_to_equations; lia);
      destruct Q as [Q|Q]; rewrite Q in DM;
      [ assert (l = 0 /\ a = 0) as [-> ->] by lia; reflexivity
      | apply Z.mod_unique_pos with (q := -1); lia ]
  end.
Local Ltac rc_lf_neq :=
  match goal with
  | E : (?l + ?a) mod 2 ^ 64 <> 0 |- ?l <> (0 - ?a) mod 2 ^ 64 =>
      let H := fresh "H" in
      intros H; apply E; rewrite H, Zplus_mod_idemp_l, Z.sub_0_l, Z.add_opp_diag_l; reflexivity
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* zlib 1.4 (      ,           ): RE-CUT for uncompress2_z's exit ([a1115] = +0x3fc) and rc ([a1115] = +0x448).
   1.4 has ONE exit (no one-byte buffer): sourceLen's shadow byte, s5 = err, len += avail_in, *sourceLen -= len,
   destLen's shadow byte through the address parked at FA + 8, *destLen -= left + avail_out through the cell parked
   at FA + 16, inflateEnd(S). Registers: s5 (x21) = sourceLen's shadow address, then err; s4 (x20) = sourceLen's
   cell; s11 (x27) = len; s3 (x19) = left; s7 = the stream; s1 = FA. The rc after inflateEnd is 1.4's:
   Z_NEED_DICT -> Z_DATA_ERROR, Z_STREAM_END -> Z_OK, Z_BUF_ERROR with len = 0 -> Z_DATA_ERROR, else err ([u2_rcZ14];
   the 1.3.1 rule tested left + avail_out). The 1.3.1 lemmas u2_exit_dst / u2_exit_buf / u2_rc stay below as
   commented-out text. *)
Definition u2_rcZ14 (ev ln : Z) : Z :=
  if ev =? 2 then 2 ^ 64 - 3
  else if ev =? 1 then 0
  else if (ev =? 2 ^ 64 - 5) && (ln =? 0) then 2 ^ 64 - 3
  else ev.

Lemma u2_exit : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
                       (S FA sl dlc lf ev ln ai sl0 ao dl0 : Z),
  getr R 21 = zw (sl / 2 ^ 3 + 2147450880) -> getr R 23 = zw S -> getr R 9 = zw FA -> getr R 20 = zw sl ->
  getr R 27 = zw ln -> getr R 19 = zw lf -> getr R 10 = zw ev ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> HIGHMEM_LO <= FA -> FA + 32 <= 2 ^ 47 ->
  AddrA.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 -> AddrA.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 ->
  dlc mod 8 = 0 -> 0 <= lf < 2 ^ 64 -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 ->
  0 <= ai < 2 ^ 32 -> 0 <= sl0 < 2 ^ 64 -> 0 <= ao < 2 ^ 32 -> 0 <= dl0 < 2 ^ 64 -> ln + ai < 2 ^ 64 ->
  (sl + 8 <= dlc \/ dlc + 8 <= sl) -> (sl + 8 <= S + 8 \/ S + 48 <= sl) -> (sl + 8 <= FA + 8 \/ FA + 24 <= sl) ->
  amem_rng sl 8 ->
  cell s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (S + 8) 4 ai -> cell s6a_segs M sl 8 sl0 ->
  cell s6a_segs M (S + 32) 4 ao -> cell s6a_segs M (FA + 8) 8 (dlc / 2 ^ 3 + 2147450880) ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (FA + 16) 8 dlc -> cell s6a_segs M dlc 8 dl0 ->
  (forall x : word, sl <= bv_unsigned x < sl + 8 -> M x <> None) ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> rng RNG (S + 8) 4 -> rng RNG (S + 32) 4 -> rng RNG (FA + 8) 16 ->
  rng RNG sl 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> rng RNG dlc 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2exit) M s6a_rom) (mkst R' (zw pcz_iend) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ier /\ getr R' 10 = zw S /\ getr R' 21 = zw ev /\ getr R' 27 = zw (ln + ai)
    /\ (forall q, reg_in q [1; 10; 11; 12; 21; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' sl 8 (sl0 - (ln + ai)) /\ cell s6a_segs M' dlc 8 (dl0 - (lf + ao))
    /\ agree_out [(sl, 8); (dlc, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZcU2ExitA ()) [] "#-sup%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g0018S1!s-$[S11g0029S12Q!s%1g002^S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003CS1;Q10Q11Q!sP%<O1S1=O1S1>pB1000S1?g003eQ!tC$4QS1@!t:$!t2&AO1S1BQ1:O2S1Cg0056S1DQ!s%@g005TS1EQ!tR$5nS1Ff;g006oS1GQ1Bg007RS1HQ!t9&!t2$IO1S1JO1S1Kg0080S1Lg008LS1MQ1BQ1KO2dO3S1NO2g008oS1Og00:3S1Pg00:PS1Qf8g00:mS1RQ1H!u;/SQ!t;&!s6&TO2S1UO2!sM'!s%M@!s%O!t<&V!s,%WO1!s$SS1X!s,%YO2O1O3Q!vr$Q1Ff<Q!vh$!uN'@!vc&ZO1S1[O1S1\Q1LQ!vY&\!vY$O2Q1Of;!sn1=!sn1!yh$]O1S1^!sf-^!sf=>!sf-2Q!x3%_O1S1`!sf-`!sf=?!u>42!vY/a!s,%bO1S1c!sx-c!x{&d!s{%8!s{1@!s{1]!sk%e!sf-e!t`=A!sc-!uE$f!s^-f!tF&g!sa-g00;JS1h!ycO@!yc1!s;%aO1S1iO1S1jO!y3FO1S1kfAO2Q1hQ1PfB!tO4V!sQ/lO2Q1RQ!{r,!y=$mO1S1nO2S1oO2!u{$Dg00;fS1pfC!sP$5O1S1q!}'$<FS1rO3Q1hg00<dfC!tJ+D!sQ$7O1S1sO2Q!ss%hQ1kfD!sJ+EQ1q!sB+EQ1DQ1pfF!s;&!s}%Q1kfF!sW+G!sW7H!sW,g00>7S1t!sU$rfHO2S1ug00>RS1vfH!ud-8O1S1wO2S1xO2O2S1yQ!s%&tQ1uQ!sT/sO2S1z!sL%{!sI$!s+%vQ1PfMfLO2Q1x!v+$>nS1|!ty&R!td$fQ!u2+Q!s7%RO2O2Q!sM+S!u3&PfU!s0$S1}!sX+U!x,'jO1S1~O1S20O2fS!sh1T!sh&!s^3jO1S21O2fTO2!tl$?H!t2&g00@YS22g00A[S23fZQ1PQ1QfVQ!#5Y$Y!sJ$BoS24g00CNS25O1Q1rO5Q22Q23f[Q1PfY!tG%24!s%-5!yp$26O1S27O1S28fR!s\+\fX!sT18O1S29O1S2:O1S2;O1S2<!sW-]Q1Pf[!wH$Q!sp0^!s?&!tN$<!u4&Y!u4,!sO+_!sB&Z!sB,!tv'!uF/`Q1Pf]!vU$!u1$=!s~$f[!sG+af\Q2<fUO5!~r$tQ1hf_g00CmS2>Q19f0O2S2?O2Q1vQ2?Q1Pf_!tm$!yM$2@g00DWS2A!zt$>fdf1O1g00E0S2BQ1=O1S2CO3O1!#<o$i201xpB1120Q1:Q2@Q!s`+ef1O1Q!sS/!sN%g00ERS2Dfe!uh&`!uh-1H!#6=$3Q2DffQ1Pfc!yK&H!#8/$2E!sB%gQ1Pfd!w7&!s:&h!s:&!w2$=!s:%i!s7%!s2$j!t?&d!t?;kfe!sS$g00FTS2Fg00FnS2Gg00GTO2S2H!|Z$H!#5`02!#5f0@!#6%3bO!#5`?O1Q1kO2S2IdQ2IQ!t3&k!~a-WO1S2JO2S2KO2S2LdQ2Lg00H:S2Mfh!uD%!w>&DQ1UQ1rO3S2NO1S2O!s<%fiQ1Pg00H[S2P!sI$Qfi!s_$O2Q1p!s2+O3!wq%g00I8S2!sK'!t`$r!s1$S2RQ!#4e&Q1pfj!s<&S!yh&S!sp&!sn,_S2T!sM&!sn$!tn$2S2U!sn$!s7%pfk!sn&V!~{%2V!sL$!sn-JFS2W!sM&Q2N!ud'Qfl!s`&X!un$!sV,lS2Y!sC&!sV-pfm!sV&Zfm!sU'Q1Q!s=+[!sM&n!u$&DQ2Mfp!sC&\Q!vp+qQ1PQ!vk+q!sG&]!vn%q!vn2S2^Q2!sL,_Q!vd2!vz'`!vd&`!vd0S2aQ2T!sK+bQ!vZ2s!s?&c!vZ&c!vZ0S2dQ2W!sK+e!v[0t!s<&f!v[-S2gQ2Y!sA+h!v\0u!s<&ifu!sV,jQ1Q!s@+k!sP&v!s6&l!vb&v!}P&!zg+q!zg&mO1S2n!vu&w!vu'qQ1Qfw!#4I%Q1p!s2+!w{+2!sF'!z]'qO2S2o!vw0x!s<&p!vw&p!sk&!si'T!sH&!si$q!zX&q!v|'qQ1pfy!si&r!v|&r!v|0Q2W!sH&Q2m!vv,z!s|&!vs+Q2Y!s;'!sN,pf{!s9$f{!zH/!s:%S2s!sJ&|!s6&t!vg&~!sm&!vQ&p+01@!vT/!s7&!vW'!s5/!vZ-!s=,Q!vR1p+01A!tA&u!vU&u!vU3!sK,Q!vM1p+01B!sd&v!vP&v!vP3!sK,!vS/p+01C!vV6!s>-!vY-p+0!y[$O2S2w!s3$!vb-!sC/x!sV,!#CM$S2y!vh%p+01H!vk5I!vk3I!vk1I!vk9I!vk;J!tD&z!vk&z!vk7J!vk;K!sd&{!vk&{!vk7K!vk8L!vk:L!vk8M!s<$!s0$!vh2!s@%S2|!sS,N!s9&}Q1Df5Q2FQ2Gg00KRS2~!}B'!v'$eS30O1S31!v4+f0O2S32Q1vf0!sN&S33f=Q!sO%4!sO,8!vO$f8!sL+5fE!sL&6!sL,@!sL%!{I'S37fM!t_%Q!tZ&!#;,$2ReS38O1S39!#Gb/!sD$S3:fUQ!sE%;!t&,P!t&%P!sL+<g00L3S3=Q1SQ1TO2S3>!#4,&SO2S3?!xi'T!tA$!vf%!s+%S3@!sC'!sQ$Ag00L[S3Bg00M7S3C!sz%f1O3pB0000i212HapB0121S3DQ3AQ3B!si'UO2S3E!t-+!sI$FQ!tg&!#@1'ZO1O1S3GO1S3HO2S3IQ!tq+3H!#69+RQ1S!s7$S3J!yr'!u+'K!tG&!to%3H!to,!ti'L!ti0!sh0!sF$M!tf'nO2S3N!tQ,1n!tQ,o!tF3O!tF01n!tF5P!v11o!tF3Q!tF'sO2S3R!tF-s!tF,z!tF3S!tF1s!tF5T!tF1z!tF3U!tF&2JO2S3V!tF,2J!tF+2K!tF3W!tF02J!tF5X!tF0!sh0!sF$Y!uf'wO2S3Z!uf-w!uf,x!tF3[!uf1w!tF5\!uf1x!tF3]p-0!~z$!#_78M[S3^g00N;S3_g00NgS3`g00OSS3a!sI%P<S3b!s1&e!s-%QF!#Hi$2S3cg00QdS3dQ1D!#NW04Q2<O1S3eO1S3fO1S3gO1S3hO1S3iO2S3jO3Q!t3$Q!sd%3gO2S3k!s:1fO2S3lQ!tP$Q3c!s=&2:O2S3mO3S3nO3O3O3g00RMS3oQ!u,'S9S3p!s1&!sc$1qO2S3q!sh'5O2S3rO3S3s!t@024Q3iO1S3tO2S3u!sB1;O2S3v!s:19O2S3wQ!t;$Q!t-,!#R#%2S3xO3S3yO3S3zO3S3{!t}&TKS3|!#4i$}Q3^Q3_Q!u5'!us'hO2S3~!s:'!uy+l!vW,wQ3sO3S40O3O3Q3|O2S41!st&!s/+!t-,}!sA3!sJ6`!t>4uO3S42!s='!t^+kQ!wC'!u/-!vk5tO1S43O2S44Q!us%Q!un&45!un4j!tK4kO3S46!v61eO2S47!s:'v!uz&8!t['!u|$9!t&<46Q!vN0:!v&'5!s/4!sA+!st'45g00U7S4;Q3_O1!t@%!s$=g00UWS4<!sS$g00V7S4=!tR$!s+,g00VUS4>Q1Df5O2S4?f8!sF'!s;$8O2f8g00W3S4@Q1DO1O4S4AO4f2!sH&4O2S4BO4f1Q!t,4!sI&7O2S4Cf6Q!si+f3!s2-8!s2,O4g00WQS4D!s7$g00WoS4Eg00XSS4F!s;'Y>S4Gg00Y]S4HQ4Hg00Z=S4IQ4EQ!sL&Q4GQ!sB$Q4Ig00Z]S4J!sB:[AS4K!sB;eS4L!vG%\PS4MQ!~''4Ng00]3S4OQ!s<&rO2S4P!u8$]ZS4QO7O6S4RQ2BQ4HO1Q!t29Q!t,'^:S4S!so$!wO$TQ4Og00^]S4U!sG%_@S4V!vs$NQ!sP&_O2O3!s3']O2S4WO3O4Q!tK$8!tH,!v4;_cS4X!td9!t{>Q4Pg00`GS4Y!tJ'@Q1!#3w$4Z!tM&!shBZg00`nS4[g00aUS4\!s<$!vg%SO2S4]Q11!#jU+O3S4^!uO'7!uOB!s=<J!uaV^Q4OQ4P!tJ'6S4_!x@HQ!x0$Q!x'$Q!w~&^!vM'3O2S4`O3S4aQ4Z!wyPb8S4b!tE9X!sY;\S4c!sB7f:O6!u;B!u5%!u+%aO2S4dQ4NO3S4eQ4Y!ww'YO2S4f!we,!yjX!sq%!#tk~1@!sk:8!#_^0S4gO1!s$aS4hO2S4i!vC$d!{yI!vp%!{o%!{d%m!{_%j!vx+O7S4k!{dDb!wDV!tK%!x\/!#ya%2S4l!xa&m!u>I!sk%l!x@&20!#4R$!u~-O7S4n!u<~T!tvOT!uS&o!tq4p!tqD!t,@W!#3?/!sra!tk%!xv'S4q!sua!|y%kO2S4r!vP0S4s!t$a!yW/AO2S4t!t<'sO2S4u!xx&j!v4h!z#11lO2S4v!t0p!v<%l!v<+w!su,!#;}W!su$`!su+x!sVB`Q4[!~p03GO1!#8|'S4yO7S4zO8O8O8S4{!s/%!s$/g00c@!t0,IO2S4|g00cbf0f2Q2Fg00dTS4}g00e4S4~O2S50Q1EQ!s9%Tf0f2O2Q4~O3dg00f@!w0$rf!tT$S51i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__p!t>%=!#QD=Q2mg00f_S5!#Qy%S5!$%v$Df5!#a,'f8O2S54f6!#`r,!#[Y'7!#[Y$7!#[Y&55Q2NQ!su,6!su&7!#m6'f3O2f9O2S57!su,|Q1tf;!sz$Pf6!#EA$58!#xb$2!t<&4hf6!#a+$58Q1oO!#wJ$59!#|A+7!#`p%Pf5!#_Y&!s?%5Q20O2f7!sX%:!sX,!#_3$S5;f9!sS+9!s:$f8!sf%!u4$;Q!$$e'Pf;!t4&oO2S5<!s;$kf<O2S5=!sH,!$%r/!s8$l!s8'5=!v],<!v]%<Q3JO2!#W00!s+b125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=f0!td%p+01_O2fQf^fPp+01^!s8$p+01`p+01af_fVf=fdfxfzf{p+01Ep+01Fp+01Gp+01Kp+01Np+01OOEi2>7__arith!{u$>i2?7__sat31!s7$?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&5!s7$Ci2D!s7&6!s7$Di2E!s7&7!s7$Ei2F!s7&8!s7$Fi2G!s7&9!s7$Gi2H!s7%40!s7$Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K2H!sT%Ki2L2H!t]%Li2M3H1!sK%Mi2N3H1!tU%Ni2O3H2!ts%Oi2P2r!uZ%Pi2Q2q!s2%Qi2R3H3!s~%Ri2S3H2!tr%Si2T3H2!u8%T!sk'U3H2!tG%Ui2V2r!tF%Vi2W2q!s2%Wi2X3H2!v\%Xi2Y3H2!s@%Yi2Z3H1!sx%Z!tr'[3H1!tr%[i2\2r!uv%\i2]2q!s2%]i2^3H1!tE%^i2_3H1!t,%_i2`3H1!uA%`!s+$Mi2a3H1!s`%ai2b2r!uS%bi2c2q!s2%ci2d2H!tW%di2e2H!vQ%ei2f2H!t\%!#6q$Li2g2H!t<%gi2h1r!s1$hi2i1q!s1$ii2j2H!tQ%ji2k2H!ud%ki2l2H!tV%l!s+$Ki2m1H!s1$m!#nj,Q!$#1%S5>!#ac$5>!}[&Q2M!#}W&!#{E'k!#{E/k!#k''V!#wG0!#}F&!#{50!#}I%5!$,]%5?!se&!s^'T!#}N'!#{/,2Z!#3c$2Z!#w#3!#}R$!#zw/!#}U&!#w#/n!sN3pfo!s9$fo!#oY,!s:&S5!#;K$p!#~<%Q1DQ2\Q2^Q2_Q2aQ2bQ2dQ2eQ2gQ2hQ2jQ!#{A$!#{7'!#z;%!#zy'x!#zy/x!#p2'p!vQ1!#z/%!#sN-2rO2S5AQ1vQ2!#pj&!vJ,!#yu&!#zU0!#sl$S5B!#98%B!vT4!#z,22s!vM2{!sG3tf|!vF/!#z7$!vC&}!s3+!#vW$@!ut1p!#y#$!#vW0A!uz+u!#vM3A!u}6v!yF%2v!uz3p!#yG,!#v@3!#y2$S5!$=I%5C!#v@6!#yW22x!#v64D!sJ3yp+01EO!#v+0!#y[%5!#?X$!tP$!$>$$S5E!v=,!#x|$S5F!v@0J!v@3J!v@+z!$+|,5G!vC&!#yQ%5H!vF1{!vF&{!vF0S5I!vI&!#yJ%5J!vL6!#xk$S5K!vL&K!vL0S5L!vO&!sN'M!v--|!vR-S5N!vU&!#y5%5O!sP-}p+01N!sR,P!uf&!#yN%5Q!v[,O!s9&RQ1DQ31Q33Q34Q35Q36Q37Q39Q3:Q3;Q3<Q3>Q3@Q3DQ3FQ3IQ3KQ3LQ3MQ3NQ3OQ3PQ3QQ3RQ3SQ3TQ3UQ3VQ3WQ3XQ3YQ3ZQ3[Q3\Q!#o4?!#fn>!s8&l!#gP$5S!#f|+5T!#in2!#i`8!#h^'wO3S5U!#f]$S5V!#iq544!t>-!s/%m!#i6/26O2S5WQ3y!sm'XO!#j5,5Y!ta&!s/,T!s/33`Q!tJBmQ3zO3S5Z!t%0[!so'[!sx4!sr+!#oZ'!uj+~O3S5\!t1'!#k?&5W!vm$!s$%!vl&]!vl3!sk+44!#nt+!#lT'~Q!vi,^!#m\>43O1S5_O2S5`Q!uJ2a!uA'!s/+]!uJ<!u<+!t$&<O2S5bQ!#mR/!w%-!tb75`Q!wv2c!tF'c!tF?!z4-Q!#mUIQ!#mP%!#lD;6O2!#l%-f2!sJ1C!sC04!#lR-!#mA2!s@%f3Q4A!#l}$?O4O4Q!#ls%!#fdR!#k8HQ4d!#ev3!#jv'J!#jv-VO2S5d!#e{L!#Ur^!#_a']O1S5eO2S5f!#]dG5fQ4[Q!#jBe_!v\VaQ5f!v>O!#cID!#aUD!#`+D!#^cD!#^'`5d!#`pmr!#gP0!sr+!#Zs5O8Q4|Q5!#I1$!#IC$!#IU$!#X{$!#Xs$!#Xk$!#Xc$!#X[$9!#X}$!#Xu$!#Xm$!#XeD!#XT'4Q1PQ54f5!#Bo,55Q!#W}'6Q!#Wl,59Q!#VZ'5;f:!#UT':Q1!#VP+5<Q5=!se&<!#VV$!#V7'<!#V73<!#V7,!#Vh$=O2!#V>+!s3$vf=!#V>t!#VDg`O2fJf!#V=$fIp!#V?'p+01bf_fOf=fdfyf{f|p!#V:&Hp+01!sR$Kp+01Lp+01Op+01POF!x^$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!s\%G!s+$!#ON$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!sJ-U!s+$V!s+$W!s+$X!s+$Y!s+$Z!sz-[!s+$\!s+$]!s+$^!s+$_!s+$!#S0%!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!#Rc%!s+$g!s+$!#YP$i!s+$j!s+$k!s+$!#RA%!s+$!#R<0!$Px%5g!#GC$5g!yY&g00g<S5hQ10f0O1Q10f1O!$?U$EQ10f2O1f1f0!$dV%DQ2>f3f2O2!s/%1O2O3S5i!{x&!sI+2f1!sI%2f!#p#$!ss%3O1!sA$!#Fw'jQ5i!sB&4O1!t$$!sB&g00gZf2!tJ%f0n20010!s#$12!s-%0i2n2b!#e,$ni2o2b!#d/$oi2p1n!s1$pS5kQ!uR45j!zx$n!s+$o!s+$pS5lf0Q19Q1G!s+$!$WL4!$f77!s%+[!#uq35m!s95nQ1LO3S5oQ1OQ5nO1S5pQ2FQ1DQ5nO!$cr&2>Q19Q5o!v`$!s1$pO2O3dO!#XO$mS5q!sP$:!t{&!s}$Q1M!s2%O2dO3Q5pO3S5rg00h>S5sQ1:Q5o!$qL$hZS5tQ1CQ1CQ5tQ1?!s%$tg00i4S5uQ23ftg00j<S5vp,2fxfrf2fsg00k=S5wO5Q!s>'1Q1O!vI1@!s/1!$[+42Q1J!v63!vF5xO1S5yf0Q5wO5O4!zL':Q1Ff1!$kl,3O1!vp&zO2Q1Og00lPS5{O1O3S5|!s^9f!sY&}O2S5~Q1Ofq!$lv$!sS7K!sS%60O2S61Q1Ofl!sS=c!sS&2O2S63!v;$PfkfjO2S64!s]+0Q1BO1S65Q!#n?&mhS66f0Q3^Q65Q5z!s/'}!s/&!ug,ZO1S67!t5$!sB4iO1S68!sB/6!sy'62Q4;Q65O1S69!#F~/2g00noS6:O3S6;!uJ,!~9$S6<Q1Fft!~E%!#8s,iQ1t!$d`%0foQ2<g00oOS6=fiQ64O2O5!sG/nQ2<Q6=!$bT$mfhO2!sH&g00olS6>Q3^g0113S6?!#=#$O2S6@g011SS6A!s9%foQ1qO4S6B!uJ$@Q!s?+n!s?$!uW$@O1S6CO3O3fs!#4b$:!$e%+t!~b$!$e%$!s<,2!$e?,S6D!u[-0!tv$!s$0i2q2M'pB012qO2i2r2R!s4%rO2i2s1b!s3$sQ5kQ!#3V05x!y1&EQ5y!~P'x!~P26E!~P,y!~P16F!~P1x!~P-x!~P&yO3S6GQ!~K%6!sT$!~F7Q!~A%u!}|+sQ5oftQ!~81f2!}40!|Z/!|B%r!{m1!|&%m!s;2!{j'lfkO2S6H!sE'65Q!z'+!yz%u!yzAp!yY&jQ6H!yu3o!sB&hQ1Pfnfi!yu+Q!yp$!yB0p!yB%!s<&BQ!yC&t!yC4u!yC/!y,C!y#'!xy'!xt%g0123S6Ig012TS6Jg013\S6KQ23fqg014bS6Lfpg015fS6MQ1DQ3^!{P%!s-%n!s-&m!s-&l!s-&k!s-&j!s-&i!s-&h!s-&g!s-&f!s-&eQ4;Q1D!#Rj:g016CS6N!s0$7JS6Og018MS6PO4S6QO3S6Rg019QS6Sg01:YS6Tg01;aS6U!$Jm3!s%I5_O1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6!sX$`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6h!$V[$6iQ1Y!tA$5O1g01<iS6jQ1rO1O4S6!ve$!w]$>1Q6:g01?9Q!sF&Q!sN-!w=$6JQ6SQ6UQ!t9%mQ1qQ28Q!ux5!tO%nO1S6oO1S6pO1S6qO1S6rO1S6sO4S6t!sx-!#c9$<!sp&!sK%uO1S6vO4S6w!sP-mQ1s!tB,!sK%xO1S6yO4S6z!uD+?kS6{g01A3S6|!u%$!v7$}!u%$1O3S6~Q6|!tH&1qO3S70O2S71!t:-!sS%<g01B9S72Q6T!so$nO1S73!v{%74!vC$YO1S75O2S76O4S77!sk'{Q6|Q74Q1YQ1!%#\$!%-O$78O3S79Q!tB%:!tB,!sR%!ws&!wF-7;!sJ'!wO/}Q2=Q2<Q73O4S7<!tD13!uP,=!t7&>!t7-3!w91xO1S7?O1S7@O4S7AQ4;Q6JO1O3S7BO3S7CO3S7DO3S7EO3S7FO3S7GO3S7HO3S7IO3S7JO3S7KO3S7LO3S7Mg01CAS7N!~J$Q1PQ2[!$>>$7O!uY+1rQ1rfFg01DKS7PQ1D!s9$D!#8b%1rf0O3i2t1zpB012t!#]h&!#]H+!#\?$!#\/+!#YpB!#Tu-!#Sb9!tK+Q1rO3f!#wO$>Q1p!s9$RQ1S!#kg$g01DiS7Q!uD'O1S7RO2S7SO2S7TO2g01EIS7UQ1rQ7Tg01ElS7VQ!#KY+rO2S7W!$YM%7!yh$X!#RI$!s<+!t>-!$ya'2S7!vf$ZO2S7[!t6$FWS7\Q7WQ7X!s+$[g01G@S7]!s4$WQ2Fp-0Q7WO2O3g01GfS7^!#8^$!t6$Df!$ZH$0!s4%Q1Dg01HKS7_Q1vf1f0O2O1i2u1y!sM$u!sS%S7`!u=%!#=d%!uF%aQ7TQ7Zg01HiS7bQ1!#Vl4R!t@0!s19R!sS&!t%$g01IOS7c!tj+J2S7dQ1R!tj&4O2i2v1m!sc$v!#Lf%7eQ1S!v\$!tl%!w]$fQ7SQ7YQ!tg82P!tgE!sJ$!tg+Q!tb'Q7dQ2P!t],!tX1g!x,$q!tX'qO2S7hQ7R!xA'g01JVS7ig01K;S7j!ta,7QQ7Q!tY:7j!tS'Qf0O1!tC&0S7k!|o,!#J@%!tG&!yW,lO<OBOBO<O6!|cE!#cl\P!#cYG4P!$:]0<!#bA+!}\>!|44!#uA$O2!}i'O4O3O6S7mO8Q5tQ4<!%,U$7nQ7n!#C$&;Q7nO1S7og01KZS7pQ23fr!#C:$g01LZS7qQ6LfqQ!#@,-pQ!#@5r!#@,?Q6NO3Q6OQ6PO4S7rQ6iO!%1t%1!#4+'4g01M^Q7nf0O2S7s!#WU&g01N@S7!#Iq$7qQ7r!#9P'2O3S7uO2i2w2bs!yT$wO2eQ!#C#%Q6QQ6kO4eQ6IQ6JQ6RQ6lQ7LQ7a!#5z%7!sJ%!su'S7vQ7vO3!sh1lO4eS7w!sk-tQ7KQ!#8h+!#LF$2S7xQ28fhfhfEQ7!}A$h!zt$E!vY$f0O!$>0$t!y=$!zr3>Q1Df!tR$y!#8\I`Q4O!$BB+!#e@@S7z!tY,0!tY%1!s>${f0fiO1!#8s'fh!#7Z/7Q!%7b$7|O2S7}O2S7~O2Q7UfhQ7~Q!#8],fhO2S80Q1v!sA$O2S81!#8[$!s;'!s~/2EO2S82O2S83O2S84O2Q7\Q80Q81!s+$4Q7]!s/$0!#8K%8!#\t$!#8F<7`fhfh!#31$fhO2Q7~Q83Q!#7i^!#7%'7fQ7}Q82!#6v_!#6E'7hQ7|Q2EQ7iQ!#6'KkQ28Q2E!#5a%2EO2!#5Y$S85O<O6Q!yk6!ya/!#r_P!$H~S17!$H~-86O7S8!#m3+87!#lyBS88!u{$tQ!${_'zO2S89!#jY-1O2S8:Q1vf1!sE&;!$q?/5S8<f0fifPO2!#6A-!#6>$!#66-7oQ!#6%/!#3_&mO2S8=!#70$1Q28O4Q!#48+Q!#430sO2O3!#:S%!#3}3t!#3}0wQ7J!~r&mQ1D!t]<sQ1O!#Wt$<!tI&S8>!tL0fi!tC/!#3W%!#4:%fmQ2<fgfgfD!t;&g!vs$!~T$h!#4/,7zQ!~W$h!~W/g!~W4<O1S8?O2S8@O2S8A!~W%gQ8A!~W0gO2S8BQ1v!sA$O2S8C!~W&!s;&!#D3/qO2S8DO2S8!~a$F!~W&BQ8C!s+$F!~W$BQ8B!~W'B!~WEgfg!~W&gO2Q8AQ8E!~Wl8@Q8D!~Wl8?!s/$!~WQ<!sc%O<S8G!~R%H!~R~!~RI9O3S8I!~P+JO7S8K!~P,K!~PE!s}$!~P/xO2S8M!yR&!~F'!s;$N!~F3Of0fhfO!~F41Pfm!#I?$8Pg01O=S8QfmO1O6!~aKhO2!$8?$!};-!~^8v!~^?w!~^1zQ7I!#>p1!%LX%ffffC!}d&f!v/$!}d$g!}d6g!}d/fQ!#<w&f!#<w2fO2S8RQ1v!sK&S8S!vr&!s;&!#<a$T!}0&RQ8S!s+$T!}0$RQ8R!}0'R!}0Efff!}0&f!#<a'!#:0%88Q8<f0fgfN!#76S8=!v@$!#7'Cy!wK?z!wK071Q7H!#7'-!$Ui'oQ21O2f0!#}G%P!#h^$2S8UQ7x!#aT'tg01O^S8Vfm!sE&W!w7&mO2S8X!#Rt&!sA$Y!s4'p!#DL%O!%,J08Zg01POS8[!$Hb%S8\!st&nO2S8]Q3E!#xH+p!$J=/!si'^!$>,/8Vfs!tK&_!sp&sO2Q!tX/u!tX8`!$>hG8V!$IE%S8a!t,&w!t,%5A!sv1bQ8[fx!uK&c!sR&xO2!uH0z!sF&d!t\3e!$?z:!zB&!#G_3!$7N,2O2S8ff!#Oh'O4S8g!#5eC!$kEVm!$m[,`!$jv$8h!#5b'i!sdB!s^+!$mN$!#L7$8j!$eY08k!$0+-!ts98kQ8iO7!$06H!}{'!{\'1!x=&lQ1P!%?/%S8m!{j+0!{{%1O2O!%\q,1!s<$S8nf!$_Q+2!sb&oQ8l!yu0!$,a'f0p+01@p+01AfZO!tk%>i2x!$YP$!$X&%xi2y!s7&!$XH$yi2z!$ZM%!#Rq$z!s+$!$+vei2{!$Zs%!tZ%{i2|!s7&!#qf$|Q8PQ!#91'!uu'!#P?&}O2S8p!v%$!s<-hO2S8!%Lq%8!%L[%1PQ8!#A'&s!s4$!%MW&!#4[171!#4[07Q7G!#9$'8U!%^:%2X!#bb$8tQ8tfB!#4|$Q8t!#9/'Q7O!#Pw@!#PmK!zc+fO3S8uQ4OQ8u!#P{G!t[,!yo%!u#$vQ8v!#Q+&f0Q2[!#:k,Q8tQ!#E4%!s1%!#:m-Q8tO2S8wQ1v!sN'S8x!#:o%!s<+EO2S8y!#:p%wQ8x!s+$yQ7]!s/$w!#:p&w!#:pC!su$t!#M}%8t!#D}'!#BQ_z!$p]e!wD+S8z!sVA8uQ4[Q!#B{'!#3#DQ!#Bg03JO2S8{!#N9,!#36%!x8$|O2S8}!w?$|Q!%jr$!~P/!xK$f4!#N@Z!|i$~!#N@'!#B`>76!#>;=77!|^1:Q7F!#>;6Q2[Q78!#><+8UQ7O!#>2+Q8WQ8ZQ8\Q!#<]2_Q!#<$JaQ8bQ8cQ!#:z<p-0!s%%!zU'!s%'!$LW15b!$L`&mQ3rO!$Ma2!$L~'v!sM-xO!$L~6!#<-1!#;|$!#<9$Bf3!$K^a!{2E5d!$Dzg!#e{$^!sr4xO8!$L'\!%2_87O6Q4y!u#Fb!t;f8!%3tC!#?g$!%3Pbi!#?Y/!t\;9O6!$M~G!$ImD!xeMw!t<a!uO%t!y{hr!$Qf,!%<T%2!t#4!#DsV!#D5078O2O3S90!wZ2!xuE!#8g'O7!$MTk=i2}4__p!#5]$}i2~4__p!#?>$~!#4];!#Ib$4!#Ib,f2O2S91!#IZ-Q1tf6!#U3$!$pl%!$~J$8!#D}%3Q1qO2!$~G3!%#&%!#B5%k!%#m$!s0$5!s0%4h!%^-$!s:$8!#F3-7!#80$!sD&5;!s:%!t/%O!$MXP!$M4B=!s+$}!s+$~!$M-%Pp!$l|+!$O<'r!s;$!s3'Q1Qf~!#M%$92O2f~p+01Ap+01B!sc%92f5fEfYfgfjflfoO!#G'$!$M/$x!s+$y!s+$!#GIk!s+${!s+$!#G3?74O2S93!w%$Q!#Fu&!#Fj$93!w'+!#=20:!#=20;Q7E!#Fj+t!$&=1AQ!#uX&!#>~E74O!#s`4!#?$$7u!#>i:;!#s&3DQ!#rO-7<Q7C!#Z]-nQ!%~v&lflf@!#?>%lQ!#Fw&fm!#Z]5m!#Z]-l!#Fo&!s0$!#Z]/lO2S94Q1v!sK&S9!{G$tQ!s;+EO2S96!#Fk$94Q95!s+$6Q7]!s/$4!#Fk%94!#Z]Dlfl!#Z]%l!#Fhh!#En?hQ!%9h-S9!#7@g!%8t'98!#b]/!#FsGhQ8m!%1N$99!#3A%1O2S9:!w7$1Q1vf2!#Fc2!#Fi,fmfUfV!#R/&!#]tL~!yW$!#F_C3O2S9;!#Fb<<!|V1>Q7B!#]w7!#]G%9<!#Fd,8P!#Fd,!{#/!s[$9<fn!sQ'f0!#G6~!#G66!zo&!z=3!#Zk~!y]-=!{+H!#ZG'9>!#>GD9>Q9=O7S9?!#ZJU8lf0O2S9@!zm%!z_%A!#;#'8l!#Z&&8o!#ZM$S9B!#Yz;f~f\!zn'!s+$!#93~!#93$1Pfl!#Xd$9CQ8QflO1O6!#9I?!{^$!%#S%!#9I1!$6e$!#9I4>!{q1!$=Y'!{A/!}M/!#vU2g!#vU=lQ2<fefef?!st&eQ!#88'f!#885f!#88-e!#88'e!#882eO2S9EQ1v!sK&S9F!#88%!s;'EO2S9G!#88%EQ9F!s+$GQ7]!s/$E!#88&E!#88Defe!#88%e!#8828LQ8Of0fffM!#Te3!wy/!#5,B9;!#pHG7@!#Tf>AO4eg01Q@S9H!x<%O2O6!s$;g01QaS9I!sf+!$Cj%kQ7MO3O4S9JeQ9Jg01Rh!s?$!t8$rQ7r!$Xq%JQ7A!s/'!$DP&!$D{+!$EF&!$EX'!$F,'!$Fe'!$G[+!$HN%Q!$I%+t!sn36k!$E1+!s$;S9Kf0O4Q!uK%rQ7rQ9KO4S9LeQ9Lg01T6S9M!vw$:Q1FfrQ6!~}$N!wL&5@!#A7%!$]:1r!$[o&\Q1LO!|q$O!$^9'S9P!sS9^!sS+QQ1Ofp!sS%R!sS9`!sS+SQ1Ofo!sS%T!sS262O2S9UQ1Ofk!sH%V!su9e!su+W!$VY'S9X!sS25}O2S9Y!$`#'S9ZQ3BO2S9[O2S9\O2S9]O2S9^O2S9_O2ffQ9MQ9PQ9_fe!s1$RQ9^fd!s1$TQ9]fc!s1$VQ9\fb!s1$XQ9[fa!s1$ZQ3Bf!u_$4!s$/!tc,!wO%!$;}$r!$;}/qQ!$<,r!$;}M9`Q72Q6iQ75O2S9a!y83!x{$Q7qQ9`Q6m!sD4Q!sD-}!sD4S!sD-h!sD4U!sD-UQ6qO1S9b!sL4W!sL1oO1S9c!sL4Y!sL1pO1S9d!sL&3BO!$Z3/S9eeQ9eeg01TQQ9`fr!}=$?!$>T$UYS9fO2S9g!$[c%9fQ1KQ9a!$[d$!s=0\Q6m!s=6^Q6}!s=6!u{$!s=5cQ9b!s=6eQ9c!s=6fQ9dO4Q4;Q9g!xP3S9hO3S9ieQ9iQ9M!#9H+rO2S9jQ1vf!&'T$S9k!#9H$!sH+qO2S9lQ1vfq!$0f&0O2S9mO2S9nO2S9o!sV0pO2S9pQ1vfp!sx&!sh$r!sK0!s>$sQ1vfo!sK&tO2S9u!sK&8]Q1vfn!$'R$9vO2S9w!sA'XQ1vfm!sA&!s'$!&S_$!#L]+!sA%zO2S9{!tD0kO2S9|Q1vfk!$7u$9!~h$~!sK0jO2S:0Q1vfj!sp%:1O2S:!v31iO2S:3Q1vfi!sp%:4O2S:5!ts'!$?g&!sf$6O2S:7!#3i$:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2Q9MQ9jQ9kQ!#MpW!#LL,4x!$0'C:!$cu$hQ1kf0O2S:BQ8:!#DC-S:Cf0fsfa!#>0&Q!#OVt!#]x+!%bK2S:D!uD,!si@!$3<$!s^,E!#O=I!#t%$!%&#&S:FQ!$2m$!s3$G!#O+1sf`!#A/+!wn$oQ:@!s/$lQ9n!v9wi!#K;0:H!xLN!uY&4h!xI%I!xI2f0frf^!xF~!xF,uO3S:J!xI2K!xIP!$D3-~O1!%5t-!xVMsO2S:L!xL&M!xY%9mO2!v54]!xV2rQ:?!s/$pQ9qQ:AQ!{}$qf\!v]a!#X$,!zpES:NQ1DQ99Q!zW1S:O!tZ$[!u&2uQ:>!s/$sQ9t!u&+pfY!u&+:NQ!sb$pfX!sb2wQ:=Q9MQ8]Q9v!#f@%!$>Ao!#mY83O6S:PO7S:Q!{NN!s+$=S:R!#h9&tQ32f1O2S:S!{Z2!#eS$S:Tf0!#9}%xO2fo!#Z:+!ubs:PQ8J!#UO,8J!uDKU!uD+f1Q8MO2Q8N!uA7Vf0Q9s!u:/!x2&yQ:<!x2$XQ9xQ:RQ!ul$9vfnfU!sQ'Q:UQ!sh$8]!s=/!sh&{Q:;!s/$4Q9z!sh,xfmfT!sh5X!s=/!sh&~Q::!s/$|Q9}!sh+!#=F$zO2flfS!w@~86!w@/6!w@KW!w@09O2Q8;!w@7Xf0Q94!u:/!ul%:2Q:9!s/$0Q:1!ul/k!z-%kfR!v]49|!s=/!so&5Q:8!s/$3Q:4!so/j!v]%jfQ!so,WQ!t`$:0!s=/!so&7Q3B!xz$0Q:6!so/i!t`%ifP!t`4:3!s=/O4!#L:3!#LB/!#AZ%g01VaS:YQ6Lfs!#LD/rQ!#LLr!#LDM:ZQ6eO2S:[O2Q1vQ:[!%rF%!u2/Q:YQ:ZQ6fO2S:\!sO&\Q9m!sO;gO2S:]!sO&]!sx>nO2S:^!sO&^!sO>oO2S:_!sO&_!#gx%!sO7pO2S:!&bd%:`!sO>qO2S:a!sO&a!sO>rO2S:b!sO&b!yv$!sO9uO2S:c!sO&c!sx>xO2S:d!sO&d!sx=7?O2S:e!sO&e!sx'!#Ne2!s$'S:feQ:feg01WeQ:ZQ!#Nk$7jQ1DO2S:gQ6A!$RU%6eQ1o!#MK$!s=0fQ9m!s=6g!sT9n!s=9oQ1x!s=6p!s=9q!s=9rQ1z!s=6u!sT9x!sT87?!sT%4;Q:gO1S:h!{y9S:iO2S:jeQ:jQ1LQ3BeQ3Beg01XnQ6Lft!}f0sQ!}ns!}fMQ:hO2S:keQ:kQ9Mg01Z7S:lQ23fvQ6Lfu!tx0t!u$t!#3`NmQ6Ag01[?S:nQ4}Q6|Q!%+|$78O3S:oQ6:O4S:pO4S:qQ1tQ!u>'!s`$Q!s[,m!$z[&2Q5eO1O1S:rO3S:s!sh&tO4S:u!sh;70!sM&vO4S:w!t7<~!sM&xO4S:y!st<9!sM&zO4S:{!sM<=!sM&|O4S:}!tj>4~O4S:~O4S;0!st>!sM$;1O4S;!~_%S;3O2S;4O2S;5O2S;6O2S;7O2S;8!#S2$!#3P$!&y$$!&_U%;9!$?&$;!%S/'Q;9!$#`$1xO2!#?P[!#El,8z!#?4I;;!t=&:SQ8}!#?,5;<f!%#6$Q!&rY&;!%S{$Q;=f8!#AT}!$9]0!#NA>!$33$!$Co+!upJ>!#A~/!&j6%1Pf1!wQ-!v-6?!%U>&Q;=!u|2O!&hC+!#re%:mQ6iO2S;@!$2$'!x^%@!t3,O2eg01\ES;AQ:mQ:oO2eQ4}p-0g01]JS;B!z?&:pO3g01]gS;C!z]'g01^kS;D!sI-S;EO4Q!ss%;EO2n!%P>&20101eQ:qeQ9MQ:uQ;8!z`/ft!#|N$;!'3E+tQ:r!tt&!xMY!#[5-!#SL?!$IR$!$V;';G!#S?F:!&b%&8lO2S;H!#S-1ufc!#R^`!#Z}K!$:b0:rO!&FA%!zRL!s]$F!z?+!w<+!uH4b!#Rh,!z&6mO2S;!&sn+!z&%I!sv,O2e!y0&:s!y}+Q!yx,tO3Q!ys,Q!yn,tO3S;J!yn,J!yn6u!yn%wQ;7!#yX%!%7l$!$Mi$!uQ$!$`&%;K!t\&S;L!uw$tQ!#b5$!sL%!$au$!sI$S;M!#Ur's!#[U+S;NQ!#Wyb!$%UE!$lH+;O!#XNC;PQ!#XN$1hQ8l!x,4S;Q!u:$!#ZZ'S;RO4!ue&rO2S;SQ8Qfr!$#1$!xI5hO2S;T!sQ&U!xL,T!vK,O2S;V!xO'70!xO7v!xO;vO3S;W!xO,W!xO6w!xO%yQ;6!#3?+;K!#35's!$[R%!#35[!#av,!~`JIQ!~U4t!#d5+!tTZ!#a1I!$c2$!~BQ!vT$8n!~;7tf_!~;A}O2S;X!~;2X!w:,!~;,6~!xj7x!xj;xO3S;Y!xj,Y!xj6y!xj%{Q;5!#@e/2]!#:x02]!#:x+Q;;Q!#>~&;9!#>t%9f9!#Tz';>Q!#<>-9!sF2!u}874O2S;Z!#<>1Z!#<>/!{i'9!u}7z!u};zO3S;[!u},[!u}6{!u}%}Q;4!#5:%q!#5:+;MO2S;\!#5$,l!|$&q!#5$-]!#5$'r!#dD+S;^Q;PQ;Q!s=$Z!s=,_!#3'$!$e$%;`Q8Qfq!#3'973O2S;a!sQ&b!v=,a!#3'0c!v@+=!v@7|!v@;|O3S;d!v@,d!v@6}!v@$;0Q;3!#8T1;LQ1tQ8YQ!%`}%1_HS;eQ23fwQ1Of0O1g01`HQ6=Q1!ue%O1S;fO4Q4~O!uP$gO2!v{,1tQ9j!w:$!s}/Q!sx%v!%Z9%!$1:$4~O3S;h!#4EZ!$C$D!#@v-!#g|;;O!$QQ$!#9>Bi!#9>%!$B]+hQ8!#g2$O!$B^5S;j!#9O$f^!|g+9MQ8YQ;h!uc4!%MASYQ4N!#57%!u-;Q8Yf!%BK%S;kg01`hS;!#MW$frQ2<Q;NQ;RQ7Vg01b7S;m!$LI'2<!za&!%i9&qO2S;nQ7^!#V:%;mQ7QQ1hg01bQ!%FN37l!%+C,!uab!&gu'!%GA$;o!uqI;n!uq,pO4S;qQ!'L^'sQ!'LO0sQ8?O2S;rO2O2fEf1g01c3S;s!sV&t!%cz$f!tN$tO2S;uQ1vQ;t!#HY$!sc%vO2S;w!{Z%!sF+;F!~6%xQ7\Q;uQ;wQ!sb1!$;N-qO1S;yO2S;zO2Q7_Q;uO1!$l{@;tQ;!$l{&!th%{Q;vQ;z!%2}9!%2/E!sJ$Q!%MX71!%MX:;|ftf!tV&ftO2Q8?Q;yQ8G!%L1$f0O4Q;!'<V$!~E5!$G]E!$asV`!$]?NlQ4[!#LT+O7S;}!#A#+}!#QoG6S;~!w,'!yL$0f1!y{$f1Q8m!xu$<!&\U%f1!$G9$vf2!$z2%S<1!#R136S<2f0!z9&3O2S<3fv!%z9$212>i303Hx!{J$30O2i312HxpB013!%y[$0O8O4O4Q!#F<1;V!#7;9Q;UO1Q!#7|,O2e!#9c-70O4!#:04~!#:0:~O3S<4!#:0'<4!#:04;0!#:0$2Q3B!#=J1;\Q!#9J4lQ;]!#9J<q!#9J/<5O2Q;iQ;j!#=M$f[!#7%1<5Q;kQ!#5d&qQ2<Q;^Q;_Q!#3/-r!#3/1r!~J$O2O2fDf1Q!#3#'s!}3%<6!~U'rO2S<7!t{%!s<,K!xY%8Q7\Q<6Q<7!sB,1PfsQ!~[$<9!~[%<6!~[I;{Q;rQ<9!~P`;|fsfs!}w&s!}w9<8Q;~Q!zR$<3fu!zH,!zA'!z;7!#AL0;c!z;<b!z;A=!z;6;1!z;:;1O3S<:!z;,:!z;62e!#tG5g01cZ!sw+!#m7$!sz$O2S<;Q:pQ3^Q<;Q:t!s/'v!s/'x!s/'z!s/'|!s/'~!s/&;1Q4;Q<;!#gH4S<<O4S<=eQ<=Q6IQ6?Q6?Q9fQ1DO2S<>Q7jO2S<?Q<!s?$!s7$p-0f0!sM+p-0f1g01dcS<@f}Q6AQ1:Q7j!$b]+6Lf{!#iv/z!s-&y!s-&x!s-&w!s-&v!s-&u!s-&!#jND!#ivLf!%:0%O1f!%aV$321si331kn200112u000121132133i341a!s?%34!s?&2u12p!z1$4S<AQ6A!v4%Q6A!v/%!#jl$O4!$e>+S<B!wO$?!sS7mQ1qO4Q28O4S<C!sN=hQ1rO4Q2!wv$D!sv@s!sv+E!sN&!sW?}!tO&!t#$F!sN<74!uL4G!s{?2=!s{+H!s{=3!uL/I!t|'I!zm$?O1S<JO3S<KO3S<LO3S<MO3S<NO3S<OO3S<PO3S<QO3S<RO3S<Sg01ehS<T!&^Q$;=!#ju$<U!#DO'<U!#Db'7RfB!#?R&RO2S<V!#D_`!#DO$;o!#DOB!#F\-!#E4&!#Da'<WQ2M!#jv%!&dB+tQ!&dB'2fO2Q1p!'^C&<XO!&`r/!s=%!&dE/2i!#9@%i!%@|/Q2T!'^X%!&d;0l!#HO$2!$]1$!sT,W!'^v%!&d;/w!tT&YQ!&`o0w!sQ3p!%@H&<Zfx!sP+!&c4$!&d1%!']h$!'ca+y!u{2z!u{,8d!u{%!%@|$!ux1z!ux5!']e$!tL$!$&,%<[!v&4{!v&5!']y$!s^$\!v4%<\!v44|!v45}!u=&!v10}!v15!$u0$f~!sM+9!v#&!$uo%!tH$]!v,%p!&c@,!&`f,BQ!&`f1B!#[T&2vO!&d$2!&cO&!&``,!&cB$vQ5!&c,$!v/-p!&cB,!&`Z,2w!y6&w!v$3p!&cO55DQ!&cs3E!sJ3!&uH$!y'-p!&c`'!v,,!'zV&DQ5FQ5GQ5HQ5IQ5JQ5LQ5MQ5NQ5OQ5PQ!&`o$!&`b$!vT%R!vT5S!vT3!%m;&!t;&!%mJ'!v^1S!v^5!sV%!#eH$S<!$/X%<^!vk7T!vk5!sd%!'zU%<_!yz&_!vx7U!vT2!u-%V!v4&!w&3V!sT3!t7$W!s<$!s0$!w42W!w42!#b2$S<`Q1!&dIB!#Y6A!#MXU8uQ!%'D-!#pxF8uQ;oO3S<aQ4YQ<a!#Mf'!#eWD!x9%!%A~$!#^\&8v!#UO,<bQ<b!wV&!#en$S!$i>&!s+$!&Le~!&Le]S<!&L\$!&LhqO:Q<@fxQ!#Cm7v!#Cm/!#CEL!s-%!$-mD!$-eM<d!%ud8O2S<eeQ!s&'6IQ<?Q<AQ<CQ<RQ!#>x%!%U$%S<fQ2EQ<fQ28Q7|fA!#>m&|O2S<g!#>mf!%Qa%EO2S<h!#>xM2E!#>s-i!}<wh!#|o0<j!}?HhQ<hO3S<k!}?$k!}?UmQ8mO2S<!#jG%Q8m!v=&mQ<m!}=0v!}='!zR=<d!#{H$<!%\h$!%^5%O2S<oeQ!s&'!xr,DQ<Q!#Ug%sQ1DQ<@fy!s|/!&@H$<!#\u'tS<p!yJ$fsQ1qfsQ2<Q8?f>!%LT&?O2S<qQ;p!wfv!#\V%!%zF'<j!%zKC<!#k>&1hf0f0O2Q<l!vn'S<sf0ft!vq-!#}3$rO2Q8QfsO1O6!w+?!%f]1O2S<teQ!s&&S<u!w+-EQ<P!|x/sO2S<v!|x$v!|x&@Q<gQ!{=x!$Z4$:J!#9SM:J!{:&w!{:$w!{:T:LQ:L!#9S':L!{7&xQ<x!{7P<n!%f;-O2S<yeQ!s&'!{+0OQ!w80FQ<N!w8%;FQ2=!s+$!zh$?Q!z]^!~pL4N!$cm%!s7+!#5L$=O2S<zO3S<{!vrQ!~{/!#@G$!#3-$!sw$|!vr0u!#3'H}O2S<}!#3''!{$&~eQ!s&'!vk,GQ<M!vk&:!#76';:!#Pf-=Q<VQ!#O1$r!#L41s!#L4+;=O2Q2c!#L,0s!#L,4<X!#E,%X!#K{3t!#K{4!#OU$hQ2i!#Kq3u!#Kq4v!#Kq6!#OO3p!#O7%fw!sM+<YQ1DQ<Z!x7$M!#N4'!u]'{Q!'7+-!#Mr$O2Q<[!ud1{!ud6!$Q?%<\!ud4|!ud5!'2>$UO2S=!%7%%=0!un4!#N929!ug3~!sG2<]p+01@!#GK1!#NP$Q!#GK'A!s6+!#BI~!#BI6<d!%Bo8O2S=1eQ!s&'!zr,HQ<L!~_/1Pft!%BJ&!~fd!#?,E!$:n'!~M$=2!#6|M=2!#3F'!#3,R!%?l%Pf0!~y%=3!#7''=!%L|%!#34Q<}!%?G-O2S=4eQ!s&'!w5,IQ<K!$$y'!#>a&rQ1q!#{D$8?f<!w7&<rQ<sf0fs!tG-!#pG-!xo>3!#<`3=5eQ!s&&S=6!t^1JQ=6Q9H!s8%!%2X8g01g3S=7fxQ<d!#_q&BQ<SO3S=8O3S=9eQ=9Q2FQ4<!#`,$=:Q=8O2Q1EQ=:g01h9S=;Q23g01i@S=<Q6cQ4~Q3^Q4}Q6:!s/,4;Q4}!#I@$S==Q3^Q1;Q9fO1g01jTS=>!&><'1S=?!sF-Q=>Q6sO1!s93v!s95y!s9476!s92!t$373!sZ5@O1Q4;!s9'!#ja5=@g01kYS=AQ5nQ9hQ:ig01leS=BQ!#L{'!#iJT3!#M'A!#L{?O2Q<<O5O7Q!x$%CdQ=Cg01mEp,2fxQ23Q!wd%==Q=@!u'%Q<<!#kQe!u,;!t}@S=DQ6N!#N{$Q5nQ5pfyQ5wg01nPQ6jQ5xO1S=EQ3^Q9fQ6U!#<X$!s4&j!$VC%!&ot/!s%$!&s/5=F!s_,UQ26!s407!s408!s409!s40:!s40;!s40<!s4,}!s/'!w}$9fg01oYS=GQ7@Q72Q9c!&&H$2S=H!sP&73!sp,3i!s~/3t!s4/43!s4/5_!s4/6V!s40W!s4+9c!s='h!s8'd!sO-[!s],m!s=-]!st0^!s40!tF,72Q9bQ6sO2S=I!sH-a!sV0b!s40c!s40d!|w%!|t$3!s$aS=JQ3^g020aS=Kg021gS=L!&]6+=H!$b4$=KQ=L!&a`+=GQ6vQ=I!%bg$;Q=K!#4Q&MQ24Q7?!t~%!$eH2!'s9R!s%[!'rtJS=N!sGCOO1S=P!$gP7!uE%!sH%QO1!$g]7!sa8n!s=9o!v?W!tH$!s$BS=R!$h]7!s=8q!s=9rQ1HQ=NO1S=S!$he7!s\8xQ!sT77?!sT825!s=9!#JM%!sB86!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=83e!s=9f!s=9g!s=9h!s=9i!s=9t!s=843!s=85_!s=86V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9!u\:`!s=9a!s=9b!s=9c!s=9d!s=%!$q&:!s$c!t>$nQ:o!s/'s!s/&70!s/&6~!s8'9!s/'=!sJ37=Q4;Q:n!#7e&T!t13!$0,$:nO2S=UQ!$kX$!s^%70!uk%!s=09!s=86~!s=%4;Q=U!#:S&Q=T!t/&<?Q9fO2S=VQ6A!s4%Q<IQ7@!sp&!s=/HQ73!s=6G!&qd+!sB4FQ76!s=6EQ6y!s=6DQ6v!s=6CQ6s!s=6B!tF-4;Q=V!#=%59S=WQ9KfzQ2FQ6?g022mS=XQ4<!%T7$2S=YQ6AQ!s9,Q!sW$O4S=Z!#JR%Yg0246!#Ed+4~!#Eg%!#Gr,Q!#Gm$=D!#FR%S=[Q!%UC&8Q=ZO3dQ50Q2FQ1:Q5pO2f6f5f4f3f2Q7PQ=:Q=8!s+$7f{Q6Lfy!#nc/!#Fot!#ncM=\f0O3i351lpB0135f1Q=;!v,7[O7f0O6ON!',O+1tg0257S=]Q=\g026<Q=WO1S=^!'&Q$tQ!'4v&Q66f0g027@g028HQ9hg029PO2Q=^O2O2Q6:O3S=_Q1!%UT&!%8\$=`Q1Ff{!'+n3h!tJ%:SS=aQ23fzQ=\Q=WO4!'/#%{!'-k'yQ5pfz!'/#00!%Px%!u'$;W!u'&bO2O1g02<YS=cQ=\fzg02=`!sD&dO3!'/Y%O2O2O2i361R!vQ$6O2!v1/Q=]Q6Lfz!xR0y!xZt!xROeQ!wX0!w,+!v|%|!v|8Q!vw%{Q=e!vw/|!vc+zQ5pf{!vw:eQ!vm%Q=cQ=ef{Q!v^4!vY%!'43>~!s}+|Q5of}!'431Q6E!'44%S=f!'47:{O!'475vO!'478uftO2S=gO!'47;~!zS%h!vL0!'4:/y!'3v%sQ=g!'4:2x!sB&qQ1Pfwf!%ic$!'4:9yQ!'4:-!s<'x!s<%!'4G%}!'4G3~!'4G^f0!{#0|!{#0{!s-&!$A/l!{#Oi!{#=!wS2!zy-}Q=i!zy/!yf0p!yf3!zy+i!zy/if}!zy5!vB,}!vB0|!vJt!vBOjQ=^f1!vB5!zx$p+01@!~F?~Q=j!vK-!#h;$!v:'}Q5pf~Q!'IU47q!s]$!vN,jf~!vN3!~A>p+01C!sx'!#iF$5op+01B!t:%!~6<!#j:$!~96z!~9:yfxO2S=k!~9<!tY$!~<%l!~<=}!}x&wQ=k!~<3|!sB&uQ1Pf{fv!~<?}!~<8|!~</!u}$!~?3!tt%!~Ba!zx$!xN%!z{/~!s-&}!{3l!%92M=^f3!zx51Ff6f1O2Q!wY2!zu,!yB%!uE%A!uE/!uV%!uPs!}EOm!|\2!{N3p!{N-!|b'4!|b'm!|b/m!sP%!|e3!vK57!$^t$!{2$D!~K>!t]%!vT%B!vT3A!v_w!vWOn!vW2D!vW/B!vW&C!vW15!vW'n!vW/n!sP%!vW0!#4<AG!t;/E!#4<%F!#4<ED!#4<6~!#4<9}f|O2S=o!#4<?Gf!'Lc>!v'%!#3x${Q=o!#4<1!x8%!sE%y!&?N&fz!#4B=p!$H+&4!s?6A!#4H2F!#4H6G!#4Ha!{529!{5-F!{5BF!{5&E!{53!s1-C!s1,B!{Vj!{>Op!{>2!z%3!+/4%!{>08!{>'p!{>/!sP&!{>1!v+/G!v+&F!v+3E!v7~!v7$!v/Oq!v/2H!v//F!v/&G!v/19!v/'q!v//q!sP%!v/-!~EBK!t9/I!~E&J!~EFH!~E6!va$!~H9p!&Hu&AO2S=r!~N@K!~NDF!~/%!wX%=r!~Q6E!~Q&}!tJ&Df~!~QBF!~Q;E!~Q3J!~Q7K!#?sb!zq'I!zq&H!zq3G!s1,F!{/~!#@;N!zt0!ya3!zt$J!zt1<!zt&!uY%I!uY3H!ud~!ud1!}UOs!|p/s!uL%!|p0!ux'L!ux/J!ux&K!sM$S=t!u{+=Q5yg02>cS=uQ=u!sK%!|4+G!$+w%S=vg02?eS=w!{T,A!sK&C!ub$!ye&!|q-F!$,\&!s['f~!s@&E!u~$!sX+!u1%S=x!$qw'!u<-!tz0!ww/J!ww3I!x&~!x&4!wzOyQ=E!wz+yp!w%$=M!wz6M!wz/K!wz&L!wz&z!u~+>Q5yQ!wu+L!w8,H!w8$S={O1S=|Q!ws/B!#4&&!u^$!wA%S=}O3Q=v!sO0@!x+'!uq$!sO'~!t|+!#3S$ef0O1Q=xQ5sQ1DQ={Q1D!u>,N!u>/L!u>&M!u>%>0!u>+?!u>0M!$Lv&!t\/C!yH/D!t\&>1O3Q!uV2!zK'Gp!zK,S>!yt,!yo$t!#76$HQ8Qp!#9,%6!wD/!w&@!sX&Q!vS+!v2,!u|9O!u|/M!u|&N!#420@!t50N!t5&J!u|2D!wZ/E!|x-!vN4!xU'Hp!xU,!uzONQ!wf@p+01IO1Q!wH$!v1,!w--Q5qQ5rQ7PQ1:Q5p!s+$!t''Q!v//O!tV%P!v-1B!tA0P!t2&L!u\2F!u\/G!v--p+01K!v[:Jp!v[0!v1-sf1Q5of0!v#/P!tz/N!#?r%O!t{1A!t{0O!tN:E!zX/F!t{2J!{V:Ip!{V,!vz,6FQ6G!vz'y!vz0S!t~/Q!t~&R!}%&3!u%+Df0!u$,R!tS&N!tS2H!vP/IO2S>4O2S>5O2O3S>6!s\&M!w[:Lp!w['S>7O2S>8O3S>9!w736E!w71R!u7/P!u7&Q!w71CQ6E!u5,Q!tW:G!vb/H!w72L!wd:Kp!wd0!t{%g02@bS>:!#F3>U!u-/S!u-&T!u-%!#F3?R!#F39M!#F3<!vy$KO2S>;O1S><!#F6=U!#F6CP!u{,JQ>;O2S>=!#F93O!y+5Np!y+%O2S>>!#FB=P!#FB:O!s?$S>?!#FE,T!#FE6U!#FE\fDQ>:!wt6T!wt/R!wt&S!y|1E!#o&+!+-F1EQ5zO2S>@Q1OQ5!#o+1!sF%}O2S>A!x9&Q!sH660O2S>B!zM,!sH5!vy$C!xe,!zZ$JO2S>DO1S>E!xe51FfG!#TF,T!xkD!xF-IQ>D!#K{5N!|_5!,UU$!w5$!xe1>?!xU6N!xU&F!xU&S>G!w3$!xX7T!xXUQ>9Q9M!#5W-!#5=-Q6EQ!#3z'!v~0DQ!+3?%!x/&S>H!sF3}!sF$p+01P!sH%I!sH260!sH+K!sH%J!sH32!t2%>4O1S>KO3S>L!w{6F!w{-S!w{5S>M!w\+Q>9!w]+>5O5S>N!sB3M!sB$7O5S>O!wf1F!wf6M!#PY2RQ>9O3S>P!wd3S!wd-S>Q!sB+!#71+T!vN,!#6\%>=O2S>RO3S>S!sC&O!sC,>O2S>Tf1O4S>U!,oY5S>VO2S>WO2S>XO2S>YO2S>ZO2S>[O2S>\O2S>]O2f0Q9MQ>HQ>]g02A<S>^!xU-Q65eS>_O2S>`!#JY/Q!#JY2P!s1,O!s1,N!s1,M!s1,L!s1,K!s1,J!s1,!#KNE!#J\M>ag02AZS>bQ=JQ>_!{j$1Q1OQ=FO1S>cf@Q>_O!'pA$:Q>cO2O!+L%$:Q>`Q>cO!%X'$:Q>c!v:$EQ1:!#vV$!{g%!#=$$!se&!s<'2Q>@f0O6i371ApB2137!w0$IQ>\Q!w'/}!w'%dO2S>e!w'&>aQ!t|&d!t|+!y4&f@Q>d!t{+!|s,!u&-e!}2/!u1&!#6M'!u81p!#<5&!u:2!sS&O2Q>Af0O6!u7-JQ>[!u7/60!u7%fO2S>g!u74f!u70K!u7%f!u72K!u71g!~y/!u70L!u77M!u7:L!u7%B!u72LQ>Z!u702!u7%hO2S>i!u74!+<h$1Q>Kf@Q>h!y>,K!u%/iQ>K!y>,E!ts/><!tl2>EO2Q>C!te2MQ>Yf<!s1$NQ>Xg02B^Q23Q>6p!#4d+!ue$Q>8g02ClS>j!x-$p!#?:&!sK&Q>5!&k_&p!#3<$!$]W$!$uR%>5O2!%bt&!sF$fyO!%b`&>k!%bw&!s@%x!s@,lO:Q>kQ>l!sb/Nfv!sH,mQ7PQ7jQ2<Q7!%r=%!td%!'zL&S>!%j'&012p!t8/Nfu!sn,oQ=BQ1=Q>8O2S>pg02EAS>q!#7B%2S>rO6!t91|!t<,OQ8?!%/p$N!$b1$>n!u{%!#;>&pQ8Vp!#<L&!$bS$r!sU'!'UQ,p!#B_&!$h~'!s+%Q8[!t5%!$h0$!sd'O!'T\0p!#H+$!'W%3!'V~1p!%3C+!sp+T!tV5V!tV7!'W%Hp!%2Q'!t0,X!t05Z!u`=Y!u`2Y!u`5[!u`8!&{/q9?!%Y5'!&yJT9AQ9@O2Q!&xu<!,10$!+zK$2!&xx~!&xx0>pQ>rO6O=!~W$OQ>WQ>j!~R&Mp!#?y+Q>7!~2/N!~237O2Q>mQ>oO:!sp$PQ>VQ1:Q2Ag02FQQ>GQ2?O2O!&xl$>!#?\5>R!#?4$sQ1!&xw$>!t9%Uf2O1O3i381opB0138S>!'%u$!#EO%1O1Q>!%`8$!s8,O2Q>sg02GYS>!t9%!t6$!t4$!#3G-Qf{!~W'!#3D8Q!#3D,v!#3D9Qfz!sk+!#3A%RO2S>wQ!#3<%=O2S>x!#3<12AQ1tQ1h!t4%!%^R$2O2S>yO2Q1vQ>yQ>!$-l$1!#3?/!~t%S>z!{z,P!|`5R!|`6S>{!|c&!~z%S>|!sj,Q!|f5S!|f6S>}!#3K5!#3$$S>~!sv,V!tb/<`!sl2?!#3GN!~|%S?1!t+,Z!uh5\!uh7?2!uh&!#3&$S?3!sj,[!uh5]!uh7?4!+|dD!%g$U!,ZP9!'-M8;}!&[/:4O6S?5O7O6!%ru+!t%9;}O6S?!&TjH!'E<$!+kF-|Q<!,GW$!,C~&Q<1!,D2+?7!#5/4!s+$=f!,D$%!{P&a!{P&CO2S?!,{4$Q?8!|{&!%y1$O!t4%O2Q?8p+01bfB!+SZ%!#5l~!#5l/wQ>xO6!vs$>UQ>uQ>Sp+01OQ>T!#3F0P!#@1+!#3F8P!#3F+?9!#3F9Pfw!#3F2TO2S?:!#3F&>O2S?;!#3F=PQ!#3<,?9!#3</>zQ>{Q>|Q!}p2>~Q!}<J?1Q?2Q?3Q!{p@!{s~!{s2?5!|5U5!'Rq$!|4-!{pRB012}!'M[0|f2!{~&3O!|$0!{t=!s+$}f0Q52!x+,bQ!{p4b!{p,!{k%afBO!,Be$!{k~!{k0?:Q?;!{k%p!%i},Q>PeQ1:Q>Qg02HdS?<Q>TQ!#Uz-f1Q?<Q>Rp!#=x0f1f0O5O5!ss/O!&^D7i393HmspB21!,I+%m!s2939i3:4__rc!s4$:!t%$9i3;4Hinv!s4$;!%x-$n211100001012!s/$0!#zI$mi3<3Hfr!sS$<!sSE=2H!$V]$=!sRC!s+$r!sL'0!sL-!+os$i3>1e!u-$>i3?5Hacc!ui%?i3@4Hac!uK%@i3A4Hsok!s4$Ai3B3Hfb!s3$Bi3C3Hv!s3%Ci3D5Hpin!sk%Di3E4Hsc!%vL$Ei3F3Hs!sx%FQ5y!#Oc&2mQ5p!s3/!$UN<r!#`''pQ1Og02IlO1fq!#eQ01!sA%KEO1!+lxJ!-Yc&!%Ru&dO3S?=!#`p-!sg3!-Z,%o!sB7N!sB%j!sB7!-\,$Q1PfifhO2S?>O!$2X+!$^N+Q3^Q65Q?=!s/&1g!s/'!u0$67!u',67!+fF$!sF08!sF-8!sF0N!s/'dQ!+lA2Q6:O!-],&!$W{$r!#g&?fmQ2<!+kg$?>!$Lb2l!sB&eQ1Pfkf!#XR$!$Lb9!%m<%!s<2l!#b:-fq!$Wx3r!$3g^ei3G2SS!zK$Gi3H2D!s2%Hi3I3Ei2!s3$Ii3J2Ei!s2$Ji3K2Rd!}-$Ki3L3Rds!s3$Li3M2R!s2%Mi3N2Rf!s2$Ni3O3Ra!#JO$Oi3P3Rai!s3$Pi3Q3Rs!sY%Qi3R2W!s~%Ri3S2W!s>%Si3T3Cd!$eQ$Ti3U4Cf1!#5\$Ui3V3CS!sZ%Vi3W3Cf8!s3$Wi3X3C!tB&Xi3Y3Cs!sh%Yi3Z3C!tO&Zi3[3CS!t7%[i3\3SAM!s3$\i3]3DSF!s3$]i3^3DSS!s3$^i3_3DSD!s3$_i3`3Hla!s3$`i3a4Hdl0!s4$ai3b3H!tQ&bi3c4Hs!sA&ci3d3H!tR&di3e3Hln!s3$ei3f3He!#6,$fi3g3Hl!vd%gi3h3Hd!uU%hi3i3Hd!x3$3ii3j2H!u{%ji3k3Hs!sL%ki3l3Hs!sL%li3m2H!u`%mi3n4HFA!s@%ni3o3HFA!s3$oi3p3HS!sg%pi3q3HS!sM%qi3r2H!uz%ri3s3H1!uD%si3t3H19!s3$ti3u3H!'dA$3ui3v3H2!sM%vi3w2H!sL%wi3x3H23!s3$xi3y3H21!s3$yi3z3!va'zi3{2!v`&{i3|3!v_'|i3}2!v^&}i3~2!v]&~i402!v\%40i412!v[%41i423dlc!s3$2i432!x|%43i442!uq%44i451!uV$4!#;^$6i461!x}$46i473RNG!s3$7o").
Qed.

(** after inflateEnd (zlib 1.4): a0 = u2_rcZ14 err len, to the epilogue *)
Lemma u2_rc14 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (ev ln : Z),
  getr R 21 = zw ev -> getr R 27 = zw ln -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ier) M s6a_rom) (mkst R' (zw pcz_u2rel) M s6a_rom)
    /\ getr R' 10 = zw (u2_rcZ14 ev ln)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R ev ln H21 H27 Hev Hln.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcz_u2ier, pcz_u2rel. symex_pc_lit.
  unfold u2_rcZ14.
  destruct (Z.eq_dec ev 2) as [E2|E2]; [|destruct (Z.eq_dec ev 1) as [E1|E1];
    [|destruct (Z.eq_dec ev (2 ^ 64 - 5)) as [E5|E5];
      [destruct (Z.eq_dec ln 0) as [EZ|EZ]|]]].
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [true] (@nil (option expr))
      [(21, ELit 2); (27, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [ln] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-2" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [false; true] (@nil (option expr))
      [(21, ELit 1); (27, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [ln] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-1" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev. subst ln.
    symexF s6a_segs u2R_C 16%nat [false; false; false; false] (@nil (option expr))
      [(21, ELit (2 ^ 64 - 5)); (27, ELit 0)] (@nil (nat * Z))
      NoRegions (@nil Z) NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-5Z" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 16%nat [false; false; false; true] (@nil (option expr))
      [(21, ELit (2 ^ 64 - 5)); (27, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [ln] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (apply Z.eqb_neq; lia).
    all: try (rewrite bv_eqb_lit0_ne; lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-5N" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace (ln =? 0) with false by (symmetry; apply Z.eqb_neq; exact EZ).
    regs_out HR 1. keep_out Hfr.
  - symexF s6a_segs u2R_C 12%nat [false; false; true] (@nil (option expr))
      [(21, EVar 34%nat); (27, EVar 32%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64)]
      NoRegions [ln; 0; ev] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-E" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace (ev =? 2) with false by (symmetry; apply Z.eqb_neq; exact E2).
    replace (ev =? 1) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ev =? 2 ^ 64 - 5) with false by (symmetry; apply Z.eqb_neq; exact E5).
    regs_out HR 1. keep_out Hfr.
Qed.

(* ---- zlib 1.4 (      ): from here to End FXG the 1.3.1 lemmas, kept as commented-out text (their code is gone) ----
(** the exit, s4 <> buf: *sourceLen -= len + avail_in, *destLen = total_out, inflateEnd(S) *)
Lemma u2_exit_dst : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
                           (S FA sl dlc o buf ev ln ai sl0 tot : Z),
  getr R 22 = zw (sl / 2 ^ 3 + 2147450880) -> getr R 23 = zw S -> getr R 9 = zw FA -> getr R 20 = zw o ->
  getr R 18 = zw ln -> getr R 21 = zw (dlc / 2 ^ 3 + 2147450880) -> getr R 19 = zw dlc -> getr R 10 = zw ev ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> HIGHMEM_LO <= FA -> FA + 32 <= 2 ^ 47 ->
  AddrA.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 -> AddrA.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 ->
  dlc mod 8 = 0 -> 0 <= o < 2 ^ 64 -> 0 <= buf < 2 ^ 64 -> o <> buf -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 ->
  0 <= ai < 2 ^ 32 -> 0 <= sl0 < 2 ^ 64 -> 0 <= tot < 2 ^ 64 ->
  (sl + 8 <= dlc \/ dlc + 8 <= sl) -> (sl + 8 <= S + 8 \/ S + 48 <= sl) -> (sl + 8 <= FA + 8 \/ FA + 24 <= sl) ->
  amem_rng sl 8 ->
  cell s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (S + 8) 4 ai -> cell s6a_segs M (FA + 16) 8 sl ->
  cell s6a_segs M sl 8 sl0 -> cell s6a_segs M (S + 40) 8 tot -> cell s6a_segs M (FA + 8) 8 buf ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 ->
  (forall x : word, sl <= bv_unsigned x < sl + 8 -> M x <> None) ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> rng RNG (S + 8) 4 -> rng RNG (FA + 8) 16 -> rng RNG sl 8 ->
  rng RNG (S + 40) 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> rng RNG dlc 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2exit) M s6a_rom) (mkst R' (zw pcz_iend) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ier /\ getr R' 10 = zw S /\ getr R' 18 = zw ev
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' sl 8 (sl0 - (ln + ai)) /\ cell s6a_segs M' dlc 8 tot
    /\ agree_out [(sl, 8); (dlc, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S FA sl dlc o buf ev ln ai sl0 tot H22 H23 H9 H20 H18 H21 H19 H10 HS HS2 HS8 HFA HFA2
    Hs Hs2 Hs8 Hd Hd2 Hd8 Ho Hb Hob Hev Hln Hai Hsl0 Htot DSD DSS DSF SAM CSs Cai Cfs Csl Ctot Cbuf CSd Ws Wd
    Rss Rai Rf Rs Rt Rds Rd.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  assert (SS : 0 <= sl / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold HIGHMEM_LO in HFA.
  unfold pcz_u2exit, pcz_iend. symex_pc_lit.
  symexF s6a_segs u2E_C 30%nat [false; false; false]
    [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (EVar 42%nat); RVal (ELit 0)]
    [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
     (18, EVar 38%nat); (21, EAdd (EShr (EVar 35%nat) 3) (ELit 2147450880)); (19, EVar 35%nat); (10, EVar 37%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64)]
    NoRegions [S; FA; sl; dlc; o; ev; ln; ai; sl0; tot; buf] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
            [eassumption | lia | first [reflexivity | lia]]).
  all: try (apply Z.eqb_neq; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "            " G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 3. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** the exit, s4 = buf: *sourceLen -= len + avail_in, left := 1 on (total_out <> 0 && err = Z_BUF_ERROR),
    inflateEnd(S) *)
Lemma u2_exit_buf : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
                           (S FA sl buf ev ln ai sl0 tot lf : Z),
  getr R 22 = zw (sl / 2 ^ 3 + 2147450880) -> getr R 23 = zw S -> getr R 9 = zw FA -> getr R 20 = zw buf ->
  getr R 18 = zw ln -> getr R 10 = zw ev -> getr R 27 = zw lf ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> HIGHMEM_LO <= FA -> FA + 32 <= 2 ^ 47 ->
  AddrA.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 ->
  0 <= buf < 2 ^ 64 -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 -> 0 <= ai < 2 ^ 32 -> 0 <= sl0 < 2 ^ 64 ->
  0 <= tot < 2 ^ 64 -> 0 <= lf < 2 ^ 64 ->
  (sl + 8 <= S + 8 \/ S + 48 <= sl) -> (sl + 8 <= FA + 8 \/ FA + 24 <= sl) -> amem_rng sl 8 ->
  cell s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (S + 8) 4 ai -> cell s6a_segs M (FA + 16) 8 sl ->
  cell s6a_segs M sl 8 sl0 -> cell s6a_segs M (S + 40) 8 tot -> cell s6a_segs M (FA + 8) 8 buf ->
  (forall x : word, sl <= bv_unsigned x < sl + 8 -> M x <> None) ->
  rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> rng RNG (S + 8) 4 -> rng RNG (FA + 8) 16 -> rng RNG sl 8 ->
  rng RNG (S + 40) 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2exit) M s6a_rom) (mkst R' (zw pcz_iend) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ier /\ getr R' 10 = zw S /\ getr R' 18 = zw ev
    /\ getr R' 27 = zw (if (tot =? 0) || negb (ev =? 2 ^ 64 - 5) then lf else 1)
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' sl 8 (sl0 - (ln + ai))
    /\ agree_out [(sl, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S FA sl buf ev ln ai sl0 tot lf H22 H23 H9 H20 H18 H10 H27 HS HS2 HS8 HFA HFA2
    Hs Hs2 Hs8 Hb Hev Hln Hai Hsl0 Htot Hlf DSS DSF SAM CSs Cai Cfs Csl Ctot Cbuf Ws Rss Rai Rf Rs Rt.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (SS : 0 <= sl / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold HIGHMEM_LO in HFA.
  unfold pcz_u2exit, pcz_iend. symex_pc_lit.
  destruct (Z.eq_dec tot 0) as [T0|T0]; [|destruct (Z.eq_dec ev (2 ^ 64 - 5)) as [E5|E5]].
  - subst tot.
    symexF s6a_segs u2E_C 30%nat [false; true; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
       (18, EVar 38%nat); (10, EVar 37%nat); (27, EVar 41%nat)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
      NoRegions [S; FA; sl; 0; buf; ev; ln; ai; sl0; lf] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite Z.pow_0_r, Z.mod_1_r; reflexivity).
    all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
              [eassumption | lia | first [reflexivity | lia]]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "             " G end.
    exists R'. eexists. split; [symex_pc_lit; exact Hms|].
    regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
    split; [zc_cthru|]. split; [zc_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
  - subst ev.
    symexF s6a_segs u2E_C 30%nat [false; true; false]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (EVar 35%nat);
       RVal (EVar 36%nat)]
      [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
       (18, EVar 38%nat); (10, ELit (2 ^ 64 - 5)); (27, EVar 41%nat)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
      NoRegions [S; FA; sl; tot; buf; 0; ln; ai; sl0; lf] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite Z.pow_0_r, Z.mod_1_r; reflexivity).
    all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
              [eassumption | lia | first [reflexivity | lia]]).
    all: try (destruct (Z.ltb_spec 0 tot); [discriminate | lia]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "             " G end.
    exists R'. eexists. split; [symex_pc_lit; exact Hms|].
    replace ((tot =? 0) || negb (2 ^ 64 - 5 =? 2 ^ 64 - 5)) with false
      by (symmetry; apply orb_false_intro; [apply Z.eqb_neq; exact T0| rewrite Z.eqb_refl; reflexivity]).
    regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
    split; [zc_cthru|]. split; [zc_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
  - symexF s6a_segs u2E_C 30%nat [false; true; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (EVar 35%nat);
       RVal (EVar 36%nat)]
      [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
       (18, EVar 38%nat); (10, EVar 37%nat); (27, EVar 41%nat)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
      NoRegions [S; FA; sl; tot; buf; ev; ln; ai; sl0; lf] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite Z.pow_0_r, Z.mod_1_r; reflexivity).
    all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
              [eassumption | lia | first [reflexivity | lia]]).
    all: try (replace ((ev + 5) mod 2 ^ 64 <? 1) with false; [reflexivity|]; symmetry; apply Z.ltb_ge;
              destruct (Z.lt_ge_cases (ev + 5) (2 ^ 64)) as [Hl|Hl]; [rewrite Z.mod_small by lia; lia|];
              replace ((ev + 5) mod 2 ^ 64) with (ev + 5 - 2 ^ 64); [lia|];
              apply Z.mod_unique_pos with (q := 1); lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "             " G end.
    exists R'. eexists. split; [symex_pc_lit; exact Hms|].
    replace ((tot =? 0) || negb (ev =? 2 ^ 64 - 5)) with true
      by (symmetry; apply orb_true_intro; right; apply negb_true_iff, Z.eqb_neq; exact E5).
    regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
    split; [zc_cthru|]. split; [zc_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** after inflateEnd: a0 = u2_rcZ err left avail_out, to the epilogue *)
Lemma u2_rc : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S ev lf ao : Z),
  getr R 18 = zw ev -> getr R 27 = zw lf -> getr R 23 = zw S ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 ->
  0 <= ev < 2 ^ 64 -> 0 <= lf < 2 ^ 64 -> 0 <= ao < 2 ^ 32 ->
  cell s6a_segs M (S + 32) 4 ao -> rng RNG (S + 32) 4 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ier) M s6a_rom) (mkst R' (zw pcz_u2rel) M s6a_rom)
    /\ getr R' 10 = zw (u2_rcZ ev lf ao)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R S ev lf ao H18 H27 H23 HS HS2 HS8 Hev Hlf Hao CO Rs.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcz_u2ier, pcz_u2rel. symex_pc_lit.
  unfold u2_rcZ.
  destruct (Z.eq_dec ev 2) as [E2|E2]; [|destruct (Z.eq_dec ev 1) as [E1|E1];
    [|destruct (Z.eq_dec ev (2 ^ 64 - 5)) as [E5|E5];
      [destruct (Z.eq_dec ((lf + ao) mod 2 ^ 64) 0) as [EZ|EZ]|]]].
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [true] (@nil (option expr))
      [(18, ELit 2); (27, EVar 32%nat); (23, EVar 33%nat)] [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47)]
      NoRegions [lf; S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "          " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [false; true] (@nil (option expr))
      [(18, ELit 1); (27, EVar 32%nat); (23, EVar 33%nat)] [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47)]
      NoRegions [lf; S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "          " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 16%nat [false; false; false; true] [RVal (EVar 34%nat)]
      [(18, ELit (2 ^ 64 - 5)); (27, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 32)]
      NoRegions [lf; S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (first [eapply zc_cell_read4]; [eassumption | lia | first [reflexivity | lia]]).
    all: try rc_lf_close.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "           " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    rewrite EZ. regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 16%nat [false; false; false; false] [RVal (EVar 34%nat)]
      [(18, ELit (2 ^ 64 - 5)); (27, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 32)]
      NoRegions [lf; S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (first [eapply zc_cell_read4]; [eassumption | lia | first [reflexivity | lia]]).
    all: try rc_lf_neq.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "           " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace ((lf + ao) mod 2 ^ 64 =? 0) with false by (symmetry; apply Z.eqb_neq; exact EZ).
    regs_out HR 1. keep_out Hfr.
  - symexF s6a_segs u2R_C 12%nat [false; false; true] (@nil (option expr))
      [(18, EVar 34%nat); (27, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64)]
      NoRegions [lf; S; ev] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "          " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace (ev =? 2) with false by (symmetry; apply Z.eqb_neq; exact E2).
    replace (ev =? 1) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ev =? 2 ^ 64 - 5) with false by (symmetry; apply Z.eqb_neq; exact E5).
    regs_out HR 1. keep_out Hfr.
Qed.
---- end of the commented-out 1.3.1 text ---- *)
End FXG.

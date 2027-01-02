(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/AS/AxSymExec3B.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 77 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 20 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec CatExec CatSim SeqExec StoreOk SymExec AxSymExec3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_AxSymExec3B () := KReplay.lz_vm "#&[NI47Corelib4Init9Datatypes4list00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2AS:AxSymExec33AX26kentry00C46Stdlib5LogicHFunctionalExtens!s1$ityIf!s?+_e!s@1!tmv4expr00!v8,7Numbers7BinNums1Z!sD/!vV26option00C!tig;!ti,B4AX2B7end_hiB!t+y4mkbcC!xaw!u,%C!vT1!xe%8eq_ind_r!zJ=prod!vpj!tg2:f!tI$ange!t,w8facts_ofI!up72eq00K!y`C2!v6=bool00C5!|U&6ZArith6BinInt1Z3lebK!{,?1!sa=add!s~>tb!vLw5two64K!ueA2!tHxmkAluK4ELinuxProcessSemantics5Riscv5Instr5aluop01K!#4${1!y$D!sH3!yd,1!~vy;!|4,I!t0y5bc_ri!t&y@!u4-_!#58k!t54?!t0$s_apart_xB!zfw>!t21!u?y=!t3/!u=x6zlit64!zkzbase!x]%!#;mzxhiBC!}\;3orb!#4rA!}]z>kdisj!z?q!}`8fk!ut<4neg!#8kw:shares_var!uOy8lin_ge0BK!#G:@2K!#@6@1!sfB1!v<w<!}j/!wEx!|d,!t,w3xhi!s~w=!{y0!t0w7!yM&!#5~wxterms!{Vy:!~#$!#;W~!#7/,_eqf!}mzxhi!t,~<!~t'!t1}A!#<^/!t6}B!#8m0!t7};!#Q[%_eqf!#TPv5sprep!#Siz!#CN0p!#CN~!#CN%p!vCyaddr!#S<yin_sides!#6Qx6sp_rng!xMy9!u2'!xGx4sp_D!#7Vylin!#Hb}5sp_h1!t${D!y?x8!x:'!t'w9!w6+!x>y>!x>,!#71|=!{T+!#8=}!~l,!#K:y?!t0-!#?0}lowbit!~wy7!t'&!{mxexpr_in!#`@<6modulo!#``<pow!#a`?2!sD=8positive!sKI3!#cU;3nat00!#_?|!#apw!}|$!xJ&_kn!zXy7ealign!#Z&x!t&%!~yz!u/&!}k}?!wF1!#4/yC!t42_eqfI!#gTL!{;~3!~2=sub!sC<4lxor!#lO=!sC?eq!s~?and!ud}4!w;Hmul!w;~pr05!v;=mul!tF}6!t%}7!t%}8!#5kymkAnd0!#5kx!t&%!t%w=and_low_split!#dv<and!|u?og!#:mw;lin_trivial!vwxlin_o!#ZJzcoeffs_divk!#kf=snd!uQw5unlin!tE=fs!#Jgy;l!ya$_div!#R2xmkMdK!#6wL!#oDy6mkSrl!#K$zand_high!}M%B!#~IM:!}>x!{1-!t-w:!yJ,!{rx!wr$!t$w>!wo1!x|y@!#3O-!#F:|:!{8%!#i3~!#R0%!#HN~!#4'+!t4}C!}U2!t8}>!#=5/!#3tyB!t31!uD}!#AZ$K!#AZ}K!#3EyA!#=;i!#9=6AndB!~0|And!x?~5mkOr!#=|zOr!t#w;or_disjoin!$$$w6is_!#8Xj!v23za!$=lO9!#I#=no!#D,z!~B&!#9=}!x0-!|Gz@!t1/!#YTJ;branch_cond!#x\z;lin_!t6%!},x:!t-,!#eW?3!#8oye!$&~$!#f8F1!#LJ;:!$E/$_map!~@xe!$3>l!xO5e!$,x~AX2B>decide!y\~2=!t10!zfzt!t,~!#o%$eq!$>9xcond_on_eq!#;#wdiff!v:~!$=2$!t/o!#I<5!#5<+!{o}6mkSl!$$Ly!t%$!u,yB!}v1!#:<>?!s<2<MemImageType7Segmen!$dDy8side!#;P$!$c\wlres!#<Sz>know_lookupA!#fPx=!t10!#:h;8list_ind!wix!~#$rel!$6Tx7rel_lit!#~D<of_natK!y5|!$2]xmkEx!uK>to_na!~Yz8xinside!#N0xelenK!~i~d04!t,w!$>X%1!y^}3!w5w9img_byt!$8<x<lit_of!t/}8fill!#RGz7!{N&!|Ty<!|T'_!$IGy9sym_state!#;Cx7script!#;F{!u6$read!#3nw8!t+'!{^x!#<F-!v<y;log!t0&!#Djxs_log!t$w6a_bas!$^/w5a_off!yEyc_hint!$[}y5extK!#}4=app!#=byflat_scBK!#3$~!#A9w7sc_dirs!x]{read!t'x6s_nex!#fuxs_know!#Av~d06K!$EC?!$0Qw:!#5E+!t,w4ext!#qkw7!|n&!%7Yws!%7Y&!~yx9ext!#j_~<!#4%&!#|v~!#;k+!t4}!#SL/!#lyyA!t20!#lzJ5instr!#D,ztepres!$DAx!t++!#91w4ssetC45stdpp9bitvector;definitions;bv_unsigned!#nB=N02!snA7Z_to_bv!#TY<shiftl!slA9bv_!tZ%!v,y_p!$t]y:conc_exp!#}6x6sr_ge!#<9zregs!xLBbv_wrap!{i~s!#<?i!#6~4enum!#q6~5sjump!#?r~d!$AMz:to_saddr!$2Dx;msize!#Xe$!$T'Hsize!#6hx!#U},1C!tZ@7Prelude6bv_eqbK!|$@2bv!%AI94True!#7~x6sr_up!#5zxridx!#3n{s!$D_w:resv_inva!$Y5w!#EV&!%F^zstoreok_sc!#B3y7!%K#$!t+z8!t+$w!$>f|luw!u0y6mkM!$@ny5mkMd!u,z=amo_alignedb!w<yamo_sz!t%}!#3hw9sadd!$+v{9!w<%uo!#]8y;amo_newval!xBx9!#Ex'!t+w;!#BC,!u4x!#@7'!#97w!#7%+!#4s|!#Ynx!#6{%!#4r{!t$x<!#4p-!x?x!|[,!#ENF6awidth!$D5{!#<n%_!$[S~M!$I<~B<!#={&!#][}!#A>,!$B-}!#TW+!t3}@!#Q%-!uB~!#N|+!t3}A!#?T/!xm~!#;F,!#cJ}!#|['!t2}!#Px%ep!#}g|ste!#?my5kcu!$BDx4kcut!$X^M!#pnw9!$h?$lit!%u/<unit!#n'{prune_zf!y2y!t+'!t'w5ktrimK!vUA!#S&y9!zT$!}i}!vW%1!}hy7!t'&!{6xkword_cu!$@r+5Arith8PeanoNat3Nat3eqb!#zk@1!#cE~d03!#Z6w!&1A%2!%5g=in!tH~04!tH>ax!tH~09!t'~!%#{i!|s4C!%]r1!#=|}!#6d'!#Cj}!uD1c!#3Aw!%aE1c!#:3~1!u:z!#6Z&!#vxzkzero_!#@Dk!t/6fill!t/~9kunk_!#BUz9!v>+!t+y!v;'!yQx!v8'!w?y>!yQ,!#Nc}!yU,!$0i~!yY'!#UY}!#AZ&!t1}D!#6R2!#Cx~rune!#5Iy!#Cx$p!#b'w5k!$J4z9br!$>yn!#=+91!xE&I!#{z<!&KEzpk_li!%G/z!#<3'K!#By~1I!u3x6pk_!$:Bl!t,<1!t,~es02!w@~!%ga-!%$t<0!tP~05!t'~!%Z|x!t''7!t'~08".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Local Set Keyed Unification.

Module AX2B.
Import AX2.
Create HintDb bceq discriminated.

Lemma p_aluop_eqb_eq : forall a b, aluop_eqb a b = true -> a = b.
Proof. intros [] []; cbn; intros; try reflexivity; discriminate. Qed.
Lemma p_mulop_eqb_eq : forall a b, mulop_eqb a b = true -> a = b.
Proof. intros [] []; cbn; intros; try reflexivity; discriminate. Qed.
Lemma p_expr_eqb_eq : forall x y, expr_eqb x y = true -> x = y.
Proof.
  induction x; destruct y; cbn; intros H; try discriminate;
    repeat match goal with
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
      end;
    repeat match goal with
      | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
      | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
      | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
      | H : aluop_eqb _ _ = true |- _ => apply p_aluop_eqb_eq in H
      | H : mulop_eqb _ _ = true |- _ => apply p_mulop_eqb_eq in H
      | H : expr_eqb ?a _ = true, IH : forall y, expr_eqb ?a y = true -> _ |- _ => apply IH in H
      end; subst; reflexivity.
Qed.

Fixpoint first_var (e : expr) : option nat :=
  match e with
  | ELit _ => None
  | EVar n => Some n
  | EAlu _ a b | EAluw _ a b | EMd _ a b | EMdw _ a b =>
      match first_var a with Some n => Some n | None => first_var b end
  | EExt _ _ _ a => first_var a
  | EBlob _ _ _ _ => None
  end.
Definition vkey_of (e : expr) : option nat := first_var (fst (lit_strip e)).
Fixpoint lset {A : Type} (l : list (list A)) (n : nat) (x : A) {struct n} : list (list A) :=
  match n, l with
  | O, [] => [[x]]
  | O, b :: rest => (x :: b) :: rest
  | S m, [] => [] :: lset [] m x
  | S m, b :: rest => b :: lset rest m x
  end.
Definition lget {A : Type} (l : list (list A)) (n : nat) : list A := nth n l [].
Lemma lget_lset : forall (A : Type) (l : list (list A)) n x m,
  lget (lset l n x) m = if Nat.eqb m n then x :: lget l m else lget l m.
Proof.
  intros A l n. revert l. unfold lget. induction n as [|n IH]; intros l x m; destruct l as [|b rest]; destruct m as [|m]; cbn [lset nth Nat.eqb]; try reflexivity.
  - destruct m; reflexivity.
  - rewrite IH. destruct (Nat.eqb m n); destruct m; reflexivity.
  - apply IH.
Qed.
Record rindex := RI { ri_vars : list (list kentry); ri_other : list kentry }.
Definition ri_bucket (ri : rindex) (k : option nat) : list kentry :=
  match k with Some n => lget (ri_vars ri) n | None => ri_other ri end.
Fixpoint mk_ri (fk : list kentry) : rindex :=
  match fk with
  | [] => RI [] []
  | K :: rest =>
      let t := mk_ri rest in
      match K with
      | KRange e' _ _ =>
          match vkey_of e' with
          | Some n => RI (lset (ri_vars t) n K) (ri_other t)
          | None => RI (ri_vars t) (K :: ri_other t)
          end
      | _ => t
      end
  end.
Definition find_rangeI (ri : rindex) (e : expr) : option (Z * Z) := find_range (ri_bucket ri (vkey_of e)) e.

Definition okey_eqb (a b : option nat) : bool :=
  match a, b with Some x, Some y => Nat.eqb x y | None, None => true | _, _ => false end.
Lemma okey_eqb_spec : forall a b, reflect (a = b) (okey_eqb a b).
Proof.
  intros [x|] [y|]; cbn; try (constructor; congruence).
  destruct (Nat.eqb_spec x y); constructor; congruence.
Qed.
Lemma ri_bucket_cons : forall t K e' lo hi k,
  K = KRange e' lo hi ->
  ri_bucket (match vkey_of e' with
             | Some n => RI (lset (ri_vars t) n K) (ri_other t)
             | None => RI (ri_vars t) (K :: ri_other t)
             end) k
  = if okey_eqb k (vkey_of e') then K :: ri_bucket t k else ri_bucket t k.
Proof.
  intros t K e' lo hi k ->. destruct (vkey_of e') as [n|] eqn:Ev; destruct k as [m|]; cbn [ri_bucket ri_vars ri_other okey_eqb]; try reflexivity.
  apply lget_lset.
Qed.
Lemma find_rangeI_eq : forall fk e, find_rangeI (mk_ri fk) e = find_range fk e.
Proof.
  intros fk e. unfold find_rangeI. induction fk as [|K rest IH].
  - cbn [mk_ri]. destruct (vkey_of e) as [n|]; cbn; [unfold lget; destruct n; reflexivity | reflexivity].
  - cbn [mk_ri]. destruct K as [a w v|a l|a l bk|lo hi|e1 m|e' lo hi|a n|a1 n1 a2 n2|a l c|a l];
      cbn [find_range]; rewrite <- ?IH; try reflexivity.
    rewrite (ri_bucket_cons (mk_ri rest) _ e' lo hi _ eq_refl).
    destruct (okey_eqb_spec (vkey_of e) (vkey_of e')) as [EQ|NE].
    + cbn [find_range]. rewrite IH. reflexivity.
    + rewrite IH. destruct (expr_eqb e e') eqn:Ee.
      * exfalso. apply NE. apply p_expr_eqb_eq in Ee. subst. reflexivity.
      * destruct (lit_strip e) as [v c] eqn:Lx. destruct (lit_strip e') as [v' c'] eqn:Le'.
        destruct (expr_eqb v v') eqn:Ev.
        -- exfalso. apply NE. unfold vkey_of. rewrite Lx, Le'. cbn [fst]. apply p_expr_eqb_eq in Ev. subst. reflexivity.
        -- destruct e; reflexivity.
Qed.

Record bctx : Type := BC {
  bc_fk : list kentry;
  bc_ffk : list kentry;
  bc_fs : list sfact;
  bc_ri : rindex
}.

Definition mkbc0 (fk : list kentry) (fs : list sfact) : bctx :=
  BC fk (facts_of fk) fs (mk_ri (facts_of fk)).

Ltac beq_crush rw :=
  repeat (first [ reflexivity
                | progress rw
                | lazymatch goal with
                  | |- ?L = _ =>
                      lazymatch L with
                      | (if ?c then _ else _) => destruct c
                      | (match ?x with _ => _ end) => destruct x
                      end
                  end ]).

Fixpoint erange_fB (fuel : nat) (bc : bctx) (e : expr) {struct fuel} : option (Z * Z) :=
  match fuel with
  | O => None
  | S fuel' =>
  let erange := erange_fB fuel' in
  match find_rangeI (bc_ri bc) e with
  | Some r => Some (clampi r)
  | None =>
  match (let l := lin_of e in
         if lin_trivial l then None
         else match lin_range (erange bc) (fst l) (snd l) with
              | Some (lo, hi) =>

                  let q := zdiv64 lo in
                  if Z.eqb q (zdiv64 hi) then Some ((lo - q * two64)%Z, (hi - q * two64)%Z) else None
              | None => None
              end) with
  | Some r => Some r
  | None =>
  match e with
  | ELit z => let v := zmod64 z in Some (v, v)
  | EVar _ => None
  | EAlu op a b =>
      match op with
      | ALU_ADD =>
          match erange bc a, erange bc b with
          | Some (al, ah), Some (bl, bh) =>
              if Z.ltb (ah + bh) two64 then Some ((al + bl)%Z, (ah + bh)%Z)
              else if Z.leb two64 (al + bl) then Some ((al + bl - two64)%Z, (ah + bh - two64)%Z)
              else None
          | _, _ => None
          end
      | ALU_SUB =>
          match erange bc a, erange bc b with
          | Some (al, ah), Some (bl, bh) =>
              if Z.leb bh al then Some ((al - bh)%Z, (ah - bl)%Z)
              else if Z.ltb ah bl then Some ((al - bh + two64)%Z, (ah - bl + two64)%Z)
              else None
          | _, _ => None
          end
      | ALU_AND =>

          match (match b, erange bc a with
                 | ELit m, Some (al, ah) =>
                     let m' := (m mod two64)%Z in
                     let j := Z.log2 (m' + 1) in
                     if (Z.eqb (m' + 1) (2 ^ j) && Z.leb (al / 2 ^ j) (ah / 2 ^ j) && Z.eqb (al / 2 ^ j) (ah / 2 ^ j))%bool
                     then Some ((al mod 2 ^ j)%Z, (ah mod 2 ^ j)%Z)
                     else let jh := Z.log2 (two64 - m') in
                          if (Z.eqb (two64 - m') (2 ^ jh) && Z.ltb jh 64)%bool
                          then Some ((al - al mod 2 ^ jh)%Z, (ah - ah mod 2 ^ jh)%Z)
                          else None
                 | _, _ => None
                 end) with
          | Some r => Some r
          | None =>
          match erange bc a, erange bc b with
          | Some (_, ah), Some (_, bh) => Some (0%Z, Z.min ah bh)
          | Some (_, ah), None => Some (0%Z, ah)
          | None, Some (_, bh) => Some (0%Z, bh)
          | None, None => None
          end
          end
      | ALU_OR =>
          match erange bc a, erange bc b with
          | Some (al, ah), Some (bl, bh) => Some (Z.max al bl, mask_cover (Z.max ah bh))
          | _, _ => None
          end
      | ALU_XOR =>
          match erange bc a, erange bc b with
          | Some (_, ah), Some (_, bh) => Some (0%Z, mask_cover (Z.max ah bh))
          | _, _ => None
          end
      | ALU_SRL =>
          match erange bc a, lit_shamt b with
          | Some (al, ah), Some s => Some ((al / 2 ^ s)%Z, (ah / 2 ^ s)%Z)
          | _, _ => None
          end
      | ALU_SRA =>
          match erange bc a, lit_shamt b with
          | Some (al, ah), Some s =>
              if Z.ltb ah (2 ^ 63) then Some ((al / 2 ^ s)%Z, (ah / 2 ^ s)%Z) else None
          | _, _ => None
          end
      | ALU_SLL =>
          match erange bc a, lit_shamt b with
          | Some (al, ah), Some s =>
              if Z.ltb (ah * 2 ^ s) two64 then Some ((al * 2 ^ s)%Z, (ah * 2 ^ s)%Z) else None
          | _, _ => None
          end
      | ALU_SLTU =>
          match erange bc a, erange bc b with
          | Some (al, ah), Some (bl, bh) =>
              if Z.ltb ah bl then Some (1%Z, 1%Z)
              else if Z.leb bh al then Some (0%Z, 0%Z) else Some (0%Z, 1%Z)
          | _, _ => Some (0%Z, 1%Z)
          end
      | ALU_SLT =>
          match erange bc a, erange bc b with
          | Some (al, ah), Some (bl, bh) =>
              if (Z.ltb ah (2 ^ 63) && Z.ltb bh (2 ^ 63))%bool then
                (if Z.ltb ah bl then Some (1%Z, 1%Z)
                 else if Z.leb bh al then Some (0%Z, 0%Z) else Some (0%Z, 1%Z))
              else Some (0%Z, 1%Z)
          | _, _ => Some (0%Z, 1%Z)
          end
      end
  | EAluw op a b =>
      match op with
      | ALU_ADD =>
          match erange bc a, erange bc b with
          | Some (al, ah), Some (bl, bh) =>
              let bl' := if Z.eqb bl bh then zsigned64 bl else bl in
              let bh' := if Z.eqb bl bh then zsigned64 bh else bh in
              if (Z.leb 0 (al + bl') && Z.ltb (ah + bh') (2 ^ 31))%bool
              then Some ((al + bl')%Z, (ah + bh')%Z) else None
          | _, _ => None
          end
      | ALU_SUB =>
          match erange bc a, erange bc b with
          | Some (al, ah), Some (bl, bh) =>
              if (Z.leb bh al && Z.ltb (ah - bl) (2 ^ 31))%bool
              then Some ((al - bh)%Z, (ah - bl)%Z) else None
          | _, _ => None
          end
      | ALU_SLL =>
          match erange bc a, lit_shamt b with
          | Some (al, ah), Some s =>
              let s' := (s mod 32)%Z in
              if Z.ltb (ah * 2 ^ s') (2 ^ 31) then Some ((al * 2 ^ s')%Z, (ah * 2 ^ s')%Z) else None
          | _, _ => None
          end
      | ALU_SRL =>
          match erange bc a, lit_shamt b with
          | Some (al, ah), Some s =>
              let s' := (s mod 32)%Z in
              if (Z.ltb ah (2 ^ 32) && (Z.ltb 0 s' || Z.ltb ah (2 ^ 31)))%bool
              then Some ((al / 2 ^ s')%Z, (ah / 2 ^ s')%Z) else None
          | _, _ => None
          end
      | ALU_SRA =>
          match erange bc a, lit_shamt b with
          | Some (al, ah), Some s =>
              let s' := (s mod 32)%Z in
              if Z.ltb ah (2 ^ 31) then Some ((al / 2 ^ s')%Z, (ah / 2 ^ s')%Z) else None
          | _, _ => None
          end
      | _ => None
      end
  | EMd op a b =>
      match op with
      | M_MUL =>
          match erange bc a, erange bc b with
          | Some (al, ah), Some (bl, bh) =>
              if (Z.leb 0 al && Z.leb 0 bl && Z.ltb (ah * bh) two64)%bool
              then Some ((al * bl)%Z, (ah * bh)%Z) else None
          | _, _ => None
          end
      | M_MULHU =>
          match erange bc a, erange bc b with
          | Some (al, ah), Some (bl, bh) =>
              if (Z.leb 0 al && Z.leb 0 bl)%bool
              then Some ((al * bl / two64)%Z, (ah * bh / two64)%Z) else None
          | _, _ => None
          end
      | M_DIVU =>
          match erange bc a, b with
          | Some (al, ah), ELit d =>
              let d' := (d mod two64)%Z in
              if Z.ltb 0 d' then Some ((al / d')%Z, (ah / d')%Z) else None
          | _, _ => None
          end
      | M_REMU =>
          match erange bc a, b with
          | Some (al, ah), ELit d =>
              let d' := (d mod two64)%Z in
              if Z.ltb 0 d' then Some (0%Z, Z.min ah (d' - 1)) else None
          | _, _ => None
          end
      | _ => None
      end
  | EMdw _ _ _ => None
  | EExt sx lo n a =>
      let w := (2 ^ (8 * Z.of_nat n))%Z in
      if sx then
        match lo, erange bc a with
        | O, Some (al, ah) =>
            if (Z.leb 0 al && Z.ltb ah (w / 2))%bool then Some (al, ah)
            else if (Nat.leb 1 n && Nat.leb n 8 && Z.leb (w / 2) al && Z.ltb ah w)%bool
                 then Some ((two64 - w + al)%Z, (two64 - w + ah)%Z) else None
        | _, _ => None
        end
      else
        match lo, erange bc a with
        | O, Some (al, ah) =>
            if (Z.leb 0 al && Z.ltb ah w)%bool then Some (al, ah) else Some (0%Z, Z.min (w - 1) (two64 - 1))
        | _, _ => Some (0%Z, Z.min (w - 1) (two64 - 1))
        end
  | EBlob sx k i n =>

      if sx then Some (0%Z, two64m1) else Some (0%Z, Z.min (2 ^ (8 * Z.of_nat n) - 1) (two64 - 1))%Z
  end
  end
  end
  end.

Definition erange0B (bc : bctx) (e : expr) : option (Z * Z) := erange_fB erange_fuel bc e.

Definition erangeB (bc : bctx) (e : expr) : option (Z * Z) :=
  let r := erange0B bc e in
  let '(e', s) := deand e in
  if Z.eqb s 0 then r else
  match erange0B bc (unlin (lin_of e')) with
  | Some (lo', hi') =>
      if Z.leb s lo' then
        match r with
        | Some (lo, hi) => Some (Z.max lo (lo' - s), Z.min hi hi')
        | None => Some ((lo' - s)%Z, hi')
        end
      else r
  | None => r
  end.

Definition base_rangeB (bc : bctx) (e : expr) : option (Z * Z) :=
  match e with ELit z => let v := (z mod two64)%Z in Some (v, v) | _ => erangeB bc e end.

Definition ealignB (bc : bctx) (e : expr) : Z := Z.max (ealign0 (bc_ffk bc) e) (pageup_align e).

Definition lin_nowrapB (bc : bctx) (e : expr) : bool :=
  let l := lin_of e in
  match lin_range (erangeB bc) (fst l) (snd l) with
  | Some (lo, hi) => (Z.leb 0 lo && Z.ltb hi two64)%bool
  | None => false
  end.

Fixpoint srl_expandB (bc : bctx) (ts : list (Z * expr)) : Z * list (Z * expr) :=
  match ts with
  | [] => (0%Z, [])
  | (k, a) :: rest =>
      let '(c, ts') := srl_expandB bc rest in
      let keep := (c, lins_e k a ts') in
      match a with
      | EAlu ALU_SRL e (ELit s) =>
          let m := (2 ^ ((s mod two64) mod 64))%Z in
          if (Z.eqb (k mod m)%Z 0%Z && lin_nowrapB bc e)%bool then
            let q := (k / m)%Z in
            let le := lin_of e in
            if Z.leb ((s mod two64) mod 64) (ealignB bc e) then
              ((c + q * fst le)%Z, fold_right (fun t acc => lins_e (q * fst t)%Z (snd t) acc) ts' (snd le))
            else
            ((c + q * fst le)%Z,
             lins_e (- q)%Z (srl_rem e m) (fold_right (fun t acc => lins_e (q * fst t)%Z (snd t) acc) ts' (snd le)))
          else keep
      | EAlu ALU_AND e (ELit mk) =>

          match highmask_s mk with
          | Some s =>
              if lin_nowrapB bc e then
                let le := lin_of e in
                ((c + k * fst le)%Z,
                 lins_e (- k)%Z (srl_rem e (2 ^ s)) (fold_right (fun t acc => lins_e (k * fst t)%Z (snd t) acc) ts' (snd le)))
              else keep
          | None => keep
          end
      | _ => keep
      end
  end.

Definition fact_nowrapB (bc : bctx) (e : expr) (hi : Z) : bool :=
  let l := lin_of e in
  match lin_range (erangeB bc) (fst l) (snd l) with
  | Some (a, b) => (Z.ltb b two64 && Z.ltb hi (a + two64))%bool
  | None => false
  end.

Definition sum_fact_xB (bc : bctx) (ts : list (Z * expr)) (lo hi : Z) : list sfact :=
  let '(c2, ts2) := srl_expandB bc ts in
  match ts2 with
  | _ :: _ => if Z.eqb c2 0 then [] else [(ts2, ((lo - c2)%Z, (hi - c2)%Z))]
  | [] => []
  end.

Fixpoint sum_factsB (bc : bctx) (kn : list kentry) : list sfact :=
  match kn with
  | [] => []
  | KRange e lo hi :: rest =>
      match e with
      | EVar _ => sum_factsB bc rest
      | _ =>
        match lin_of e with
        | (c, (_ :: _ :: _) as ts) =>
            if fact_nowrapB bc e hi then (ts, ((lo - c)%Z, (hi - c)%Z)) :: sum_fact_xB bc ts (lo - c)%Z (hi - c)%Z ++ sum_factsB bc rest
            else sum_factsB bc rest
        | _ => sum_factsB bc rest
        end
      end
  | _ :: rest => sum_factsB bc rest
  end.

Lemma bc_fk_mkbc0 : forall fk fs, bc_fk (mkbc0 fk fs) = fk. Proof. reflexivity. Qed.
Lemma bc_ffk_mkbc0 : forall fk fs, bc_ffk (mkbc0 fk fs) = facts_of fk. Proof. reflexivity. Qed.
Lemma find_rangeI_mkbc0 : forall fk fs, find_rangeI (bc_ri (mkbc0 fk fs)) = find_range (facts_of fk).
Proof. intros. apply functional_extensionality. intros e. apply find_rangeI_eq. Qed.
#[export] Hint Rewrite bc_fk_mkbc0 bc_ffk_mkbc0 find_rangeI_mkbc0 : bceq.
Ltac bcfe := repeat (apply functional_extensionality; intros ?).

Lemma erange_fB_eqf0 : forall fk fs fuel, erange_fB fuel (mkbc0 fk fs) = erange_f fuel (facts_of fk).
Proof.
  intros fk fs fuel. induction fuel as [|f IH]; bcfe; [reflexivity|].
  cbn [erange_fB erange_f]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite erange_fB_eqf0 : bceq.

Lemma erange0B_eqf0 : forall fk fs, erange0B (mkbc0 fk fs) = erange0 fk.
Proof. intros. bcfe. unfold erange0B, erange0. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite erange0B_eqf0 : bceq.
Lemma erangeB_eqf0 : forall fk fs, erangeB (mkbc0 fk fs) = erange fk.
Proof. intros. bcfe. unfold erangeB, erange. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite erangeB_eqf0 : bceq.
Lemma base_rangeB_eqf0 : forall fk fs, base_rangeB (mkbc0 fk fs) = base_range fk.
Proof. intros. bcfe. unfold base_rangeB, base_range. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite base_rangeB_eqf0 : bceq.
Lemma ealignB_eqf0 : forall fk fs, ealignB (mkbc0 fk fs) = ealign fk.
Proof. intros. bcfe. unfold ealignB, ealign. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite ealignB_eqf0 : bceq.
Lemma lin_nowrapB_eqf0 : forall fk fs, lin_nowrapB (mkbc0 fk fs) = lin_nowrap fk.
Proof. intros. bcfe. unfold lin_nowrapB, lin_nowrap. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_nowrapB_eqf0 : bceq.
Lemma srl_expandB_eqf0 : forall fk fs, srl_expandB (mkbc0 fk fs) = srl_expand fk.
Proof.
  intros fk fs. apply functional_extensionality; intros ts.
  induction ts as [|[k a] rest IH]; intros; bcfe; [reflexivity|].
  cbn [srl_expandB srl_expand]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite srl_expandB_eqf0 : bceq.
Lemma fact_nowrapB_eqf0 : forall fk fs, fact_nowrapB (mkbc0 fk fs) = fact_nowrap fk.
Proof. intros. bcfe. unfold fact_nowrapB, fact_nowrap. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite fact_nowrapB_eqf0 : bceq.
Lemma sum_fact_xB_eqf0 : forall fk fs, sum_fact_xB (mkbc0 fk fs) = sum_fact_x fk.
Proof. intros. bcfe. unfold sum_fact_xB, sum_fact_x. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite sum_fact_xB_eqf0 : bceq.
Lemma sum_factsB_eqf0 : forall fk fs, sum_factsB (mkbc0 fk fs) = sum_facts fk.
Proof.
  intros fk fs. apply functional_extensionality; intros kn.
  induction kn as [|K rest IH]; intros; bcfe; [reflexivity|].
  cbn [sum_factsB sum_facts]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite sum_factsB_eqf0 : bceq.

Definition mkbc (fk : list kentry) : bctx := mkbc0 fk (sum_factsB (mkbc0 fk []) fk).
Lemma bc_fk_mkbc : forall fk, bc_fk (mkbc fk) = fk. Proof. reflexivity. Qed.
Lemma bc_ffk_mkbc : forall fk, bc_ffk (mkbc fk) = facts_of fk. Proof. reflexivity. Qed.
Lemma bc_fs_mkbc : forall fk, bc_fs (mkbc fk) = sum_facts fk fk.
Proof. intros. unfold mkbc. cbn [bc_fs mkbc0]. rewrite sum_factsB_eqf0. reflexivity. Qed.
Lemma find_rangeI_mkbc : forall fk, find_rangeI (bc_ri (mkbc fk)) = find_range (facts_of fk).
Proof. intros. unfold mkbc. apply find_rangeI_mkbc0. Qed.
#[export] Hint Rewrite bc_fk_mkbc bc_ffk_mkbc bc_fs_mkbc find_rangeI_mkbc : bceq.
Lemma erange_fB_eqf : forall fk fuel, erange_fB fuel (mkbc fk) = erange_f fuel (facts_of fk).
Proof. intros. unfold mkbc. apply erange_fB_eqf0. Qed.
#[export] Hint Rewrite erange_fB_eqf : bceq.

Lemma erange0B_eqf : forall fk, erange0B (mkbc fk) = erange0 fk.
Proof. intros. unfold mkbc. apply erange0B_eqf0. Qed.
#[export] Hint Rewrite erange0B_eqf : bceq.
Lemma erangeB_eqf : forall fk, erangeB (mkbc fk) = erange fk.
Proof. intros. unfold mkbc. apply erangeB_eqf0. Qed.
#[export] Hint Rewrite erangeB_eqf : bceq.
Lemma base_rangeB_eqf : forall fk, base_rangeB (mkbc fk) = base_range fk.
Proof. intros. unfold mkbc. apply base_rangeB_eqf0. Qed.
#[export] Hint Rewrite base_rangeB_eqf : bceq.
Lemma ealignB_eqf : forall fk, ealignB (mkbc fk) = ealign fk.
Proof. intros. unfold mkbc. apply ealignB_eqf0. Qed.
#[export] Hint Rewrite ealignB_eqf : bceq.
Lemma lin_nowrapB_eqf : forall fk, lin_nowrapB (mkbc fk) = lin_nowrap fk.
Proof. intros. unfold mkbc. apply lin_nowrapB_eqf0. Qed.
#[export] Hint Rewrite lin_nowrapB_eqf : bceq.
Lemma srl_expandB_eqf : forall fk, srl_expandB (mkbc fk) = srl_expand fk.
Proof. intros. unfold mkbc. apply srl_expandB_eqf0. Qed.
#[export] Hint Rewrite srl_expandB_eqf : bceq.
Lemma fact_nowrapB_eqf : forall fk, fact_nowrapB (mkbc fk) = fact_nowrap fk.
Proof. intros. unfold mkbc. apply fact_nowrapB_eqf0. Qed.
#[export] Hint Rewrite fact_nowrapB_eqf : bceq.
Lemma sum_fact_xB_eqf : forall fk, sum_fact_xB (mkbc fk) = sum_fact_x fk.
Proof. intros. unfold mkbc. apply sum_fact_xB_eqf0. Qed.
#[export] Hint Rewrite sum_fact_xB_eqf : bceq.
Lemma sum_factsB_eqf : forall fk, sum_factsB (mkbc fk) = sum_facts fk.
Proof. intros. unfold mkbc. apply sum_factsB_eqf0. Qed.
#[export] Hint Rewrite sum_factsB_eqf : bceq.

Definition lin_test_relB (bc : bctx) (c : Z) (ts : list (Z * expr)) (test : Z -> Z -> bool) : bool :=
  match bc_fs bc with
  | [] => false
  | fs =>
      match sum_subst fs ts 0 0 false with
      | (ts', (lo0, hi0), true) =>
          match lin_range (erangeB bc) c ts' with
          | Some (lo, hi) => test (lo + lo0)%Z (hi + hi0)%Z
          | None => false
          end
      | _ => false
      end
  end.

Definition lin_testB (bc : bctx) (c : Z) (ts : list (Z * expr)) (test : Z -> Z -> bool) : bool :=
  match lin_range (erangeB bc) c ts with
  | Some (lo, hi) => if test lo hi then true else lin_test_relB bc c ts test
  | None => lin_test_relB bc c ts test
  end.

Definition lin_srangeB (bc : bctx) (e : expr) : option (Z * Z) :=
  let l := lin_of e in
  let j := srl_scale_need (snd l) in
  if (if Z.leb 0 j then Z.leb j 24 else false) then
    let sc := (2 ^ j)%Z in
    let ts := List.map (fun t => ((sc * fst t)%Z, snd t)) (snd l) in
    let '(c2, t2) := srl_expandB bc ts in
    let '(c3, t3) := (if has_srl t2 then srl_expandB bc t2 else (0%Z, t2)) in
    match lin_range (erangeB bc) (sc * fst l + c2 + c3)%Z t3 with
    | Some (lo', hi') =>
        let lo := zcdiv lo' sc in let hi := (hi' / sc)%Z in
        if (if Z.leb 0 lo then (if Z.leb lo hi then Z.ltb hi two64 else false) else false) then Some (lo, hi) else None
    | None => None
    end
  else None.

Definition lin_nowrapRB (bc : bctx) (e : expr) : bool :=
  let l := lin_of e in
  let '(c2, t2) := srl_expandB bc (snd l) in
  if lin_testB bc (fst l + c2)%Z t2 (fun lo hi => (Z.leb 0 lo && Z.ltb hi two64)%bool) then true
  else
    match lin_srangeB bc e with Some _ => true | None => false end.

Definition lin_apart0B (bc : bctx) (b1 : expr) (k1 n1 : Z) (b2 : expr) (k2 n2 : Z) : bool :=
  (lin_nowrapRB bc b1 && lin_nowrapRB bc b2 &&
   let l1 := lin_of b1 in let l2 := lin_of b2 in
   lin_testB bc (fst l2 + k2 - fst l1 - k1)%Z (lsub_e (snd l2) (snd l1))
            (fun lo hi => (Z.leb n1 lo || Z.leb hi (- n2))%bool))%bool.

Definition lin_apartB (bc : bctx) (b1 : expr) (k1 n1 : Z) (b2 : expr) (k2 n2 : Z) : bool :=
  if shares_var b1 b2 then lin_apart0B bc b1 k1 n1 b2 k2 n2 else false.

Definition lin_brangeB (bc : bctx) (e : expr) : option (Z * Z) :=
  let l := lin_of e in
  match bc_fs bc with
  | [] => None
  | fs =>
      match sum_subst fs (snd l) 0 0 false with
      | (ts', (lo0, hi0), true) =>
          match lin_range (erangeB bc) (fst l) ts' with
          | Some (lo, hi) =>
              let lo' := (lo + lo0)%Z in let hi' := (hi + hi0)%Z in
              if (Z.leb 0 lo' && Z.ltb hi' two64)%bool then Some (lo', hi') else None
          | None => None
          end
      | _ => None
      end
  end.

Definition xloB (bc : bctx) (e : expr) : option Z :=
  match e with
  | ELit z => Some (zlit64 z)
  | _ => match erangeB bc e with
         | Some (lo, _) => Some lo
         | None => match lin_brangeB bc e with
                   | Some (lo, _) => Some lo
                   | None => match lin_srangeB bc e with Some (lo, _) => Some lo | None => None end
                   end
         end
  end.

Definition xhiB (bc : bctx) (e : expr) : option Z :=
  match e with
  | ELit z => Some (zlit64 z)
  | _ => match erangeB bc e with
         | Some (_, hi) => Some hi
         | None => match lin_brangeB bc e with
                   | Some (_, hi) => Some hi
                   | None => match lin_srangeB bc e with Some (_, hi) => Some hi | None => None end
                   end
         end
  end.

Fixpoint xt_nowrapB (bc : bctx) (ts : xterms) : bool :=
  match ts with [] => true | (e, _) :: r => lin_nowrapRB bc e && xt_nowrapB bc r end.

Definition lin_ge0_scaledB (bc : bctx) (c : Z) (ts : list (Z * expr)) : bool :=
  let j := srl_scale_need ts in
  if (if Z.ltb 0 j then Z.leb j 24 else false) then
    let sc := (2 ^ j)%Z in
    let ts' := List.map (fun t => ((sc * fst t)%Z, snd t)) ts in
    let '(c2, t2) := srl_expandB bc ts' in
    let '(c3, t3) := (if has_srl t2 then srl_expandB bc t2 else (0%Z, t2)) in
    lin_testB bc (sc * c + c2 + c3)%Z t3 (fun lo _ => Z.leb 0 lo)
  else false.

Definition lin_ge0B (bc : bctx) (pos neg : xterms) : bool :=
  (xt_nowrapB bc pos && xt_nowrapB bc neg &&

   (if lin_testB bc (xt_const pos - xt_const neg)%Z (lsub_e (xt_lin pos) (xt_lin neg)) (fun lo _ => Z.leb 0 lo) then true
    else let '(c2, t2) := srl_expandB bc (lsub_e (xt_lin pos) (xt_lin neg)) in
         if lin_testB bc (xt_const pos - xt_const neg + c2)%Z t2 (fun lo _ => Z.leb 0 lo) then true
         else
         if (if has_srl t2 then
               let '(c3, t3) := srl_expandB bc t2 in
               lin_testB bc (xt_const pos - xt_const neg + c2 + c3)%Z t3 (fun lo _ => Z.leb 0 lo)
             else false) then true
         else
           lin_ge0_scaledB bc (xt_const pos - xt_const neg)%Z (lsub_e (xt_lin pos) (xt_lin neg))))%bool.

Definition xinside0B (bc : bctx) (b1 : expr) (k1 : Z) (n1 : expr) (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
  if lin_ge0B bc [(b1, k1)] [(b2, k2)] then lin_ge0B bc [(b2, k2); (n2, 0%Z)] [(b1, k1); (n1, 0%Z)] else false.

Definition xinside_numB (bc : bctx) (b1 : expr) (k1 : Z) (n1 : expr) (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
  match xloB bc b2, xhiB bc b2 with
  | Some lo2, Some hi2 =>
      if Z.eqb lo2 hi2 then
        match base_rangeB bc b1, xhiB bc n1, xloB bc n2 with
        | Some (lo1, hi1), Some h1, Some l2 => Z.leb (lo2 + k2) (lo1 + k1) && Z.leb (hi1 + k1 + h1) (lo2 + k2 + l2)
        | _, _, _ => false
        end
      else false
  | _, _ => false
  end.

Definition xinside_andB (bc : bctx) (b1 : expr) (k1 : Z) (n1 : expr) (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
  match n1 with
  | ELit nn =>
      let '(e', s) := deand b1 in
      if Z.ltb 0 s then
        let j := Z.min (ealignB bc b1) 48 in
        if (Z.eqb (k1 mod 2 ^ j) 0 && Z.leb 0 nn && Z.leb nn (2 ^ j) && xt_div [(b2, k2); (n2, 0%Z)] (2 ^ j))%bool then
          if lin_ge0B bc [(e', (k1 - s)%Z)] [(b2, k2)] then
            if lin_ge0B bc [(b2, k2); (n2, 0%Z)] [(e', (k1 + 1)%Z)] then lin_ge0B bc [(e', (- s)%Z)] [] else false
          else false
        else false
      else false
  | _ => false
  end.

Definition xinsideB (bc : bctx) (b1 : expr) (k1 : Z) (n1 : expr) (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
  if xinside_andB bc b1 k1 n1 b2 k2 n2 then true else
  if shares_var b1 b2 then xinside0B bc b1 k1 n1 b2 k2 n2
  else if novars b2 then
    (if xinside_numB bc b1 k1 n1 b2 k2 n2 then true
     else if novars n1 then false else xinside0B bc b1 k1 n1 b2 k2 n2)
  else false.

Definition sub_itvB (bc : bctx) (b : expr) (k n : Z) (c : saddr) (m : expr) : bool :=
  if (if (expr_eqb b (a_base c) && Z.leb (a_off c) k)%bool then
        match xloB bc m with Some ml => Z.leb (k + n) (a_off c + ml) | None => false end
      else false)
  then true
  else
    if (Z.leb 0 n && Z.ltb n two64)%bool then xinsideB bc b k (ELit n) (a_base c) (a_off c) m else false.

Fixpoint kdisj_apartB (bc : bctx) (kn : list kentry) (b1 : expr) (k1 n1 : Z) (b2 : expr) (k2 n2 : Z) : bool :=
  match kn with
  | [] => false
  | KDisj c1 m1 c2 m2 :: rest =>
      if (if sub_itvB bc b1 k1 n1 c1 m1 then sub_itvB bc b2 k2 n2 c2 m2 else false) then true
      else if (if sub_itvB bc b1 k1 n1 c2 m2 then sub_itvB bc b2 k2 n2 c1 m1 else false) then true
      else kdisj_apartB bc rest b1 k1 n1 b2 k2 n2
  | _ :: rest => kdisj_apartB bc rest b1 k1 n1 b2 k2 n2
  end.

Definition ranges_apartB (bc : bctx) (b1 : expr) (k1 n1 : Z) (b2 : expr) (k2 n2 : Z) : bool :=
  if (match base_rangeB bc b1, base_rangeB bc b2 with
      | Some (lo1, hi1), Some (lo2, hi2) =>
          (Z.leb (hi1 + k1 + n1) (lo2 + k2) || Z.leb (hi2 + k2 + n2) (lo1 + k1))%bool
      | _, _ => false
      end) then true
  else if kdisj_apartB bc (bc_fk bc) b1 k1 n1 b2 k2 n2 then true
  else lin_apartB bc b1 k1 n1 b2 k2 n2.

Definition sub_itv_xB (bc : bctx) (b : expr) (k : Z) (n : expr) (c : saddr) (m : expr) : bool :=
  xinsideB bc b k n (a_base c) (a_off c) m.

Fixpoint kdisj_apart_xB (bc : bctx) (kn : list kentry) (b1 : expr) (k1 : Z) (n1 : expr) (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
  match kn with
  | [] => false
  | KDisj c1 m1 c2 m2 :: rest =>
      if (if sub_itv_xB bc b1 k1 n1 c1 m1 then sub_itv_xB bc b2 k2 n2 c2 m2 else false) then true
      else if (if sub_itv_xB bc b1 k1 n1 c2 m2 then sub_itv_xB bc b2 k2 n2 c1 m1 else false) then true
      else kdisj_apart_xB bc rest b1 k1 n1 b2 k2 n2
  | _ :: rest => kdisj_apart_xB bc rest b1 k1 n1 b2 k2 n2
  end.

Definition end_hiB (bc : bctx) (b : expr) (k : Z) (n : expr) (lo1 hi1 h1 : Z) : option Z :=
  match n with
  | ELit _ => None
  | _ => if (if Z.leb 0 (lo1 + k) then Z.ltb (hi1 + k + h1) two64 else false)
         then match find_rangeI (bc_ri bc) (mkAlu ALU_ADD (mkAlu ALU_ADD b (ELit k)) n) with
              | Some (_, ehi) => Some ehi
              | None => None
              end
         else None
  end.

Definition ranges_apart_xB (bc : bctx) (b1 : expr) (k1 : Z) (n1 : expr) (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
  match n1, n2 with
  | ELit z1, ELit z2 => ranges_apartB bc b1 k1 (zlit64 z1) b2 k2 (zlit64 z2)
  | _, _ =>
    if (match base_rangeB bc b1, base_rangeB bc b2, xhiB bc n1, xhiB bc n2 with
        | Some (lo1, hi1), Some (lo2, hi2), Some h1, Some h2 =>
            if (Z.leb (hi1 + k1 + h1) (lo2 + k2) || Z.leb (hi2 + k2 + h2) (lo1 + k1))%bool then true
            else
            if match end_hiB bc b1 k1 n1 lo1 hi1 h1 with Some e1 => Z.leb e1 (lo2 + k2) | None => false end then true
            else match end_hiB bc b2 k2 n2 lo2 hi2 h2 with Some e2 => Z.leb e2 (lo1 + k1) | None => false end
        | _, _, _, _ => false
        end) then true
    else if kdisj_apart_xB bc (bc_fk bc) b1 k1 n1 b2 k2 n2 then true
    else if negb (shares_var b1 b2) then false
    else if lin_ge0B bc [(b2, k2)] [(b1, k1); (n1, 0%Z)] then true
    else lin_ge0B bc [(b1, k1)] [(b2, k2); (n2, 0%Z)]
  end.

Fixpoint disj_sidesB (bc : bctx) (kn : list kentry) (b1 : expr) (k1 n1 : Z) : list (saddr * expr) :=
  match kn with
  | [] => []
  | KDisj c1 m1 c2 m2 :: rest =>
      let r := disj_sidesB bc rest b1 k1 n1 in
      let r1 := if sub_itvB bc b1 k1 n1 c2 m2 then (c1, m1) :: r else r in
      if sub_itvB bc b1 k1 n1 c1 m1 then (c2, m2) :: r1 else r1
  | _ :: rest => disj_sidesB bc rest b1 k1 n1
  end.

Fixpoint disj_sides_xB (bc : bctx) (kn : list kentry) (b1 : expr) (k1 : Z) (n1 : expr) : list (saddr * expr) :=
  match kn with
  | [] => []
  | KDisj c1 m1 c2 m2 :: rest =>
      let r := disj_sides_xB bc rest b1 k1 n1 in
      let r1 := if sub_itv_xB bc b1 k1 n1 c2 m2 then (c1, m1) :: r else r in
      if sub_itv_xB bc b1 k1 n1 c1 m1 then (c2, m2) :: r1 else r1
  | _ :: rest => disj_sides_xB bc rest b1 k1 n1
  end.

Fixpoint in_sidesB (bc : bctx) (D : list (saddr * expr)) (b2 : expr) (k2 n2 : Z) : bool :=
  match D with
  | [] => false
  | (c, m) :: r => if sub_itvB bc b2 k2 n2 c m then true else in_sidesB bc r b2 k2 n2
  end.

Fixpoint in_sides_xB (bc : bctx) (D : list (saddr * expr)) (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
  match D with
  | [] => false
  | (c, m) :: r => if sub_itv_xB bc b2 k2 n2 c m then true else in_sides_xB bc r b2 k2 n2
  end.

Definition mk_sprepB (bc : bctx) (b1 : expr) (k1 : Z) (n1 : expr) : sprep :=
  SPrep (base_rangeB bc b1) (xhiB bc n1)
        (match n1 with ELit z1 => disj_sidesB bc (bc_fk bc) b1 k1 (zlit64 z1) | _ => [] end)
        (disj_sides_xB bc (bc_fk bc) b1 k1 n1).

Definition ranges_apart_pB (bc : bctx) (sp : sprep) (b1 : expr) (k1 : Z) (n1 : expr)
           (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
  match n1, n2 with
  | ELit z1, ELit z2 =>
      let m1 := zlit64 z1 in let m2 := zlit64 z2 in
      if (match sp_rng sp, base_rangeB bc b2 with
          | Some (lo1, hi1), Some (lo2, hi2) =>
              (Z.leb (hi1 + k1 + m1) (lo2 + k2) || Z.leb (hi2 + k2 + m2) (lo1 + k1))%bool
          | _, _ => false
          end) then true
      else if in_sidesB bc (sp_D sp) b2 k2 m2 then true
      else lin_apartB bc b1 k1 m1 b2 k2 m2
  | _, _ =>
    if (match sp_rng sp, base_rangeB bc b2, sp_h1 sp, xhiB bc n2 with
        | Some (lo1, hi1), Some (lo2, hi2), Some h1, Some h2 =>
            if (Z.leb (hi1 + k1 + h1) (lo2 + k2) || Z.leb (hi2 + k2 + h2) (lo1 + k1))%bool then true
            else
            if match end_hiB bc b1 k1 n1 lo1 hi1 h1 with Some e1 => Z.leb e1 (lo2 + k2) | None => false end then true
            else match end_hiB bc b2 k2 n2 lo2 hi2 h2 with Some e2 => Z.leb e2 (lo1 + k1) | None => false end
        | _, _, _, _ => false
        end) then true
    else if in_sides_xB bc (sp_Dx sp) b2 k2 n2 then true
    else if negb (shares_var b1 b2) then false
    else if lin_ge0B bc [(b2, k2)] [(b1, k1); (n1, 0%Z)] then true
    else lin_ge0B bc [(b1, k1)] [(b2, k2); (n2, 0%Z)]
  end.

Lemma lin_test_relB_eqf : forall fk, lin_test_relB (mkbc fk) = lin_test_rel fk.
Proof. intros. bcfe. unfold lin_test_relB, lin_test_rel. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_test_relB_eqf : bceq.
Lemma lin_testB_eqf : forall fk, lin_testB (mkbc fk) = lin_test fk.
Proof. intros. bcfe. unfold lin_testB, lin_test. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_testB_eqf : bceq.
Lemma lin_srangeB_eqf : forall fk, lin_srangeB (mkbc fk) = lin_srange fk.
Proof. intros. bcfe. unfold lin_srangeB, lin_srange. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_srangeB_eqf : bceq.
Lemma lin_nowrapRB_eqf : forall fk, lin_nowrapRB (mkbc fk) = lin_nowrapR fk.
Proof. intros. bcfe. unfold lin_nowrapRB, lin_nowrapR. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_nowrapRB_eqf : bceq.
Lemma lin_apart0B_eqf : forall fk, lin_apart0B (mkbc fk) = lin_apart0 fk.
Proof. intros. bcfe. unfold lin_apart0B, lin_apart0. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_apart0B_eqf : bceq.
Lemma lin_apartB_eqf : forall fk, lin_apartB (mkbc fk) = lin_apart fk.
Proof. intros. bcfe. unfold lin_apartB, lin_apart. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_apartB_eqf : bceq.
Lemma lin_brangeB_eqf : forall fk, lin_brangeB (mkbc fk) = lin_brange fk.
Proof. intros. bcfe. unfold lin_brangeB, lin_brange. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_brangeB_eqf : bceq.
Lemma xloB_eqf : forall fk, xloB (mkbc fk) = xlo fk.
Proof. intros. bcfe. unfold xloB, xlo. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite xloB_eqf : bceq.
Lemma xhiB_eqf : forall fk, xhiB (mkbc fk) = xhi fk.
Proof. intros. bcfe. unfold xhiB, xhi. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite xhiB_eqf : bceq.
Lemma xt_nowrapB_eqf : forall fk, xt_nowrapB (mkbc fk) = xt_nowrap fk.
Proof.
  intros fk. apply functional_extensionality; intros ts.
  induction ts as [|[e k] rest IH]; intros; bcfe; [reflexivity|].
  cbn [xt_nowrapB xt_nowrap]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite xt_nowrapB_eqf : bceq.
Lemma lin_ge0_scaledB_eqf : forall fk, lin_ge0_scaledB (mkbc fk) = lin_ge0_scaled fk.
Proof. intros. bcfe. unfold lin_ge0_scaledB, lin_ge0_scaled. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_ge0_scaledB_eqf : bceq.
Lemma lin_ge0B_eqf : forall fk, lin_ge0B (mkbc fk) = lin_ge0 fk.
Proof. intros. bcfe. unfold lin_ge0B, lin_ge0. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_ge0B_eqf : bceq.
Lemma xinside0B_eqf : forall fk, xinside0B (mkbc fk) = xinside0 fk.
Proof. intros. bcfe. unfold xinside0B, xinside0. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite xinside0B_eqf : bceq.
Lemma xinside_numB_eqf : forall fk, xinside_numB (mkbc fk) = xinside_num fk.
Proof. intros. bcfe. unfold xinside_numB, xinside_num. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite xinside_numB_eqf : bceq.
Lemma xinside_andB_eqf : forall fk, xinside_andB (mkbc fk) = xinside_and fk.
Proof. intros. bcfe. unfold xinside_andB, xinside_and. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite xinside_andB_eqf : bceq.
Lemma xinsideB_eqf : forall fk, xinsideB (mkbc fk) = xinside fk.
Proof. intros. bcfe. unfold xinsideB, xinside. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite xinsideB_eqf : bceq.
Lemma sub_itvB_eqf : forall fk, sub_itvB (mkbc fk) = sub_itv fk.
Proof. intros. bcfe. unfold sub_itvB, sub_itv. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite sub_itvB_eqf : bceq.
Lemma kdisj_apartB_eqf : forall fk, kdisj_apartB (mkbc fk) = kdisj_apart fk.
Proof.
  intros fk. apply functional_extensionality; intros kn. apply functional_extensionality; intros b1. apply functional_extensionality; intros k1. apply functional_extensionality; intros n1. apply functional_extensionality; intros b2. apply functional_extensionality; intros k2. apply functional_extensionality; intros n2.
  revert b1 k1 n1 b2 k2 n2. induction kn as [|K rest IH]; intros; bcfe; [reflexivity|].
  cbn [kdisj_apartB kdisj_apart]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite kdisj_apartB_eqf : bceq.
Lemma ranges_apartB_eqf : forall fk, ranges_apartB (mkbc fk) = ranges_apart fk.
Proof. intros. bcfe. unfold ranges_apartB, ranges_apart. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite ranges_apartB_eqf : bceq.
Lemma sub_itv_xB_eqf : forall fk, sub_itv_xB (mkbc fk) = sub_itv_x fk.
Proof. intros. bcfe. unfold sub_itv_xB, sub_itv_x. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite sub_itv_xB_eqf : bceq.
Lemma kdisj_apart_xB_eqf : forall fk, kdisj_apart_xB (mkbc fk) = kdisj_apart_x fk.
Proof.
  intros fk. apply functional_extensionality; intros kn. apply functional_extensionality; intros b1. apply functional_extensionality; intros k1. apply functional_extensionality; intros n1. apply functional_extensionality; intros b2. apply functional_extensionality; intros k2. apply functional_extensionality; intros n2.
  revert b1 k1 n1 b2 k2 n2. induction kn as [|K rest IH]; intros; bcfe; [reflexivity|].
  cbn [kdisj_apart_xB kdisj_apart_x]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite kdisj_apart_xB_eqf : bceq.
Lemma end_hiB_eqf : forall fk, end_hiB (mkbc fk) = end_hi fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##B\p%1p'2g0000g000PO1g001mS10g002oS11g004JS12Q11Q12!s%%g004hS13Q12O1i202h1pB1120S14i213hi!s6%1S15i223lo!s6%2S16i231n!s4$3S17i241k!s4$4g005JS18g006hS19f0O1!t]$8CS1:f0O1!tQ$0!tQ$7Q18Q19f1O1f0O2Q1:f!s/&2!sI$1Q16!sI&2O1!sB$3Q1:f2!s1'!sp+5!sM&3O1!sD&4Q1:f3!s3,2!sQ'4!sQ&4O1!sF+5Q1:f4!s5/!sU+!v=%!sZ&5O1!sM-6Q1:f5!s712g009^!th$3g00:<S1;!w5%O2S1<O1i251e!vJ$5S1=g00:\S1>g00<;S1?f6O1O1Q!s?$=XS1@!tO,1!s1'f4g00>2S1A!s5$g00>TS1B!sP,BQ1Bg00?4S1Cg00?QS1Dg00?oS1Ef4f6O2O2g00@LS1FQ1EQ1Ef3f6O2f!s>&iS1G!s0$BCS1Hn010!s#$20000S1I!t7$<!t\+1g00BcS1Jg00D=S1KQ1JQ1Kf7g00DiS1L!uJ$3f5O3S1MO1Q!v/'!sh+0g00FDQ12f0O2i261pi271zi283ehin2001126000120127128S1NQ!uu&i291xn101129000210!sR$!sE'!u41Q!vE3Q1CQ1DQ1Ef6f8O2O2Q!v1+5f8O2f4O2Q1GO2Q!v#5O!v#23!uo%!uu&9Q1Lf8!up$7O3S1PO1Q!u+,!u#KS1QQ!s%,!u3<7f9!u316f9O2f5!u3=R!u324!u30:Q1Lf9!u3$8O3S1S!u3ZTQ1Ti2:2n0i2;2opi2<1ai2=2b0i2>2sxi2?2loi2@2k0i2A1in0112300081!xZ$112:3112;12<12=!s1D4112>12?12:125!s4&@12A12:!|R0!u%'!vt0!{B2Q1>Q1?f8O1Q1MO2!uyV!t+0O!t+8:O1Q1P!t+XS1UQ!s%,!t8-R!t88;O1Q1S!t8ZVQ1V!wc~:O3i2B1opB012Bg00Ff!u4,1!|r/!w}6!{s13f5!{s1!{o$f1!{s;!vJ87O1!{x06Q1Lf5!{x$4O3!xze!u%15f7!u%14f7O2f3!u%P9!u%28Q1Lf7!u%$6!u%ZS1WQ!s%,UQ1U!xq~:O2g00G@g00HbQ19!#;R$O1g00J>!s3$6Q!#;W-8!sJ&!#<q/7Q1:f6!s91O3ei2C2x4!ys$CO5i2D2x3!s4$DO5i2E2x2!s4$EO5i2F2x1!s4$FO5i2G2x0!s4$GO5!s-$9O5i2H2fk!s4$Ho").
Qed.
#[export] Hint Rewrite end_hiB_eqf : bceq.
Lemma ranges_apart_xB_eqf : forall fk, ranges_apart_xB (mkbc fk) = ranges_apart_x fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "#%&Op%1p%2p%3p'2g0000S10g000PS11O1g001mS12g002oS13g004JS14Q13!s%$4Q!s:$>TS15i202n2pB1120i212k!s2%1S16i222b!s5%2S17i232n1!s5$3S18i242k!s5%4S19g00KeS1:g006hS1;f0O!tX%MKS1<f0O1!tI$2!tL$8Q1:Q1;f1O1f0O2Q1<f!s/&4!sI$3Q17!sI&2O1!sB$3Q1<f2!s1'3!sM'6!sM&3O1!sD&4Q1<f3!s3,!tC+3Q15!u^%!sZ&4O1!sO+5Q1<f4!s5/!tX+5!sU&5O1!sH-6Q1<f5!s713g009^S1=!w++!s+$4Q14g004hS1>Q14O1i252h!vY%5i263hi!s3%6i273lo!s3%7i281n!s1$8i291k!s1$9i2:1b!s1$:S1?g008CS1@f6O1Q!s5$=XS1A!u'$3Q15f!un&f2g00NnS1BQ1;f9O1f8f7g00PRS1C!wM$!sQ$C!w|$7S1D!sh$5Q1>g00:<S1E!u=%O2S1FQ15g00QmS1G!st+O2S1HQ!sM'Q15f0Q1>Q!sS$Q!sN%<!sN'I!sN64!s{%SOS1JQ1;f?O1f<O2S1K!sE+Q!s@%@O1f:O2S1L!tr%g00TjS1Mg00?4S1Ng00?oS1OQ1Of5f?O2f1O2Q1Of3f<O2O2Q1NQ!sD%2f<O2!z5%Of6f?O2O2O2S1Pg00UGS1Q!u{+!ty&:f@f?f>f6f5f1O6Q1Nf0Q1Of4f=!s`%Rg00BCS1Si2;1xi2<2e1n10112;00021012<00Q1Q!sz/=f<f;!y]$0!sz-7f@!sz%TQ1Si2=2e2!sp2=00n010!s#$200!s43!s]$>2h!s]0112>!sA$!s;2500i2?2p0i2@3lo2i2A3hi2n200112?00012112@12A!sc5?00i2B1p!sT&B!sT'7126!sT5B!uw&!x&&UgS1U!y]&g00WLS1V!s5&O1S1Wf8f7!w7$4f3O8!s`/XhS1Xg00YFS1Yf8f5O2O1S1ZQ1S!sJ+ZeS1[!t+,\DS1\!z<$3!{3&]g00\dS1^!s9%f5f4O4S1_g00]DQ1]O1S1`O3S1aQ1\Q1]Q!sP+8f7O4S1b!s>36g00?QS1cO4Q1`O3O3S1dO3!u0$!tY'!sZ'b!sH$S1e!s7'_!st33Q!so0fO3!xb>1S1g!s71!s41!{6-!}N-;!|_'h!}vA>!sN'i!}v:!}W&AO1f>O2S1j!s@3B!~3'k!tX'M!}D,5fA!}b/>!}b3>!}b/A!}b'lQ!}]5<fBfAf@!}]6!~A$S1m!zT2!}M6<!~G$=!}M6B!sj%n!sj5!}GE!}AJ!},L!}$UQ!|{%;O1Q!|v%;!|v%of:f9!|z'!|v-Q1XQ1Yf:f7!|l%p!|l+!{4&;!{4,!zr'7f6O4S1q!{C&r!sF3:f9O4S1s!|`4!{R1t!|C/!t5-s!s~&u!s7'q!so35!so1v!|CCw!|C?S1xQ!s%,!|O7<O1f;O2S1y!|OA?!sN'z!|OABO1f?O2S1{!s@3CO1f=O2S1|!|O8B!|O/?!|O3?!|O/B!|O'}!|O6=fC!|Q$!|O5!#:2%~!|OE=!#;r%!|O5C!sj$20!|O~!|O~!|O&<!|O+<!|O$21f;!|Q,!|O5;f8!|O$22!|O3!sp$e!{%3;f:O4S23!s>39!{A024!|2/<!|2+23!|2%25Q1d!{dB26!{d@27Q27i2C2z2i2D2opi2E1ai2F2sxi2G2loi2H1ei2I1in011!t1$81012C111283112D12E12:!s1D4112F12G12812H!s4&912I128!}198O1f7O2S28!}1A;!sN'9!}1A>!}Y&2:!s@3?O1f9O2S2;!}18>!}1/;!}13;!}1/>!}1&2<!}169!#9n%!}15<!s[%=!}1E9f<!zK$!}15!#;F$2>!}1~!}1~!}1&8!}1+8!}1%?!#DP+f2!}157f4!}1%@!}138!#:Z44f3O4S2A!|N&BQ1v!|q/!sX$!#:o&2A!sd32!}T1C!}1CD!}1?!{X9:!zF'E!{XA=!sN'F!{XA@!#9I%2G!s@3A!{r'H!{X8@!{X/=!{X3=!{X/@!{X'I!{X6;fAf@f?!{X6!|7$S2J!{XE;!|B$<!{X6A!sj%K!{X~!{X~!{X&:!{X+:!{X%L!#C2+f4!{X59f6!{X%M!{X3:!{X56f5O4S2N!{X&O!#9h3f8O4S2P!#Cl3!{R1Q!|5/!t5,2P!s~&R!s7'N!}%4!so1S!|CCT!#:N@UQ!s%+1xQ1xi2J2z1n0112300081112J!#:9q!#Ya3]dS2V!wk%Q!#YW62W!~<2g00_ES2X!w5$2!~9;2Xf<!sF:4!sk%`dS2Yf?f<O2!~-,2Yf@f:O2!tB'P!}=5Q1@!}>&!#X,&7Q1R!}0D!s]%!#Wh-7Q1T!|{TS2Z!|~aS2[!}%aS2\!v3+g00b<S2]f9!|u/!#V}/Q!#Ve0c^S2^f9Q1aQ!#UB&!s6%eQ!#TaC2_!{6A`!y@2Q2Xf;!x<%!y;<>!sF:!x|'Af>!y62B!yH%!t8%l!y69C!#S^/7Q!#SNE!s]%!#SQ-7Q!#SAUS2a!y6cb!y6cc!v3,2]f;!#Ie-!#S81!#S&,2^f;Q1rQ!#R'&!s6%uQ!#QJC2d!y+AeQ!s%+!y55<f;!y5@?!sF:!x{,?!y52Cf=!y5,}!y59D!#PD/7Q!#P4E!s]%!#P7-7Q!#P#US2f!y5cg!y5ch!y50<!#HQ%!#Ov5!#Oh-2^f<Q1eQ!#O-&!s6$!#NsGi!y5AjQ2j!#NL~!#NL22Xf8f7!z3@;!sF:!yy'>!zS%!s8-?f9!z3+!#MC6Q1@!yR&!#MF&7Q!#M6E!s]%!#M9-7Q!#M%US2k!z3cl!z3cm!z308!#:K-!#Lx0!#Lj-2^f8Q!#LH,!s6$1rQ!#KuDn!z3AoQ!y+5:!x2%!y+<=!sF:!xr'@!#4#$!#:Z/;!y+,I!y+9B!#Jr/7Q!#JbE!s]%!#Je-7Q!#JUUS2p!y+cq!y+cr!y+0:!#:F-!#JL0!#J>-2^f:Q2OQ!#I?&!s6%RQ!#H^Ds!y+AtQ!s%,eQ2e!#HX~S2uO3i2K1opB012KQ1=Q10Q11!$#d%9i2L2b!#|N$Li2M2k!#|O$MS2vQ2]f6O1Q2vQ!#|/7Q!#{[,!#Sp&!#{8<!#{&:Q!#zo/LQ!#Fwb!yBcw!x|+f2Q!#vl17!sB$!#sXP!#sJ<!#s<<!#s--kQ!#Cqb!v0cx!v0,4Q!#o~1!v0%!#mE@2yQ!s%+!v<3!#m7<!#m%<!#ls-|Q!#@xb!v<cz!v<,5Q!#ik1!v<$!#guB{Q2{!#@$~!#@$3!#g@;!#g2<!#f|-2;Q!#>#b!w:c|!w:,1Q!#ct1!w:%!#a~O!#ap<!#ab<!#aT-2HQ!#;'b!v0c!#KH+f3Q!#^L1!v0%!#[kA~Q!s%,yQ2y!#[e~Q2uO3pB012:Q!$8%+!$8+-!$9M%!$<#$!$;v$!$;m$!$;d$!#:M$S30Q2Vf6O1Q30!#:A8f2!#\_96!xr&!#8=,Q2]f9!#8@28S31!#8CK!#6$,Q2]f;!#6'28S32!#6-E33Q!s%+!ss&z!t#0<!#3n28S34!#3qE35Q35!#3q~!#3q%!}V-Q2]f8!}Y38S36!}\L!{A-Q2]f:!{D38S3!{GG38Q!s%,3Q33!{G~!{G2g00e:S39Q39Q15i2N3neg!{%$Ni2O3pos!s3$OS3:Q2^!{6%:!#BQ9!#dU'!zw/!za&!#5'$!#_m+f2!#_e%2Q1Qf2!#_b%2!v700!vS?!{KD!{5&!tG%!#['+f4!#[$%!tG$4!#Z}%!tG\S3;Q!s%+1!{w4!{a%!s>&!#VI+f5!#VF%!tS$5!#VC%!tS^<Q3<!|K~!|K7!|5%!s>&!#Qg+f1!#Qd%!uQ$1!#Qa%!xGd!|w-!|a%!s>&!#M&+f3!#M#%!tG$3!#L|%!vr^=Q!s%,;Q3;!#9l~!#9l5>Q14O!#9V$HS3>Q2Y!}4%>!}4C1!#L_]f8!$,n$!s5'9f:O1!#Le~!#LeE!#3R2!#kI2S3?!yJ81!#LU]f:f>!u~/!$0}$!#L[~!#L[D!#512!#hC2S3@!s73AQ!s%+!v23!#LKTf;f?!v2/<f=O1!#LQ~!#LQE!#6h2!#e@2S3B!s73CQ3C!#LA~!#LAef7!$A8$!}K,9O1!#LG~!#LGE!#8G2!#b=2S3D!}<A!#L7Uf9!yy$!}K-;O1!#L=~!#L=E!#9~2!#_72S3E!s73FQ!s%,AQ3A!#9?~!#9?+K!#9?,F!#9?+GQ2X!#9?$G!#9?Jf2!$5`$!x+8f5!sC$!#}hbQ1QQ!#7nAf4!$-$$!tU97!#:H$b!tUf!#6E3HQ!s%+!ta25!}_%!ta98!zm%g!taf!#4t3IQ3I!#4t~!#4t1f1f7!u_=4!sC$!#p/b!u_$!#3K@f3!$YF$!tU96!#5}$q!tUf!}z4JQ!s%,HQ3H!}z~!}z4!#j1$f6!#j;+!#N=A!$/C+Q2]f9!#Vg$!$/>0!$-F@!sc'!$%|24!$%|4!$%1A3KQ!s%+!so&!#|j25!#|j4!#{wA3LQ3L!#L]~!#L]&!#wX21!#wX4!#ve@!sc'!#rC23!#rC4!#qPA3MQ!s%,KQ3K!z@~!z@%i2P1l!zE$Pg00FfQ!z2+!$qI$5f1Q2V!u=%!#]\&4f3!$;='Q2oQ!#sV80!$$u~!$$u/7f6!#zo?:!sF:4!sF$Yf=!$6Y$!s8->!$=$$!t8%!$GI/=!$GI-:!$GI2:!$GI-=!$GI$!y',!t0+1!$%Y&<!#{U'!$GI+!$Px%!#4c/!#{b8?!|b&!$7+'!$GI'>!sj9!$GF~!$GFk2]f7!}8/f1!$G446f3O2O1!#{q/7!$E[23f2O4S3!$G+$Q2S!#|3'7Q!$G9'3!$F931!$F9-!#|V@!~r@2`!s%-tQ2t!~%~!zk$VQ1;f6!$}8%fU!s1$6!$PH%!s='h6!s='J!s=/i\!s='[!s=/k;!s='B!s=/l^!s='U!s=/nF!s=%g005!t+0oo!sV'!#:p$:!sC&f!$|Y-7Q1<!xb/f0O7O3ei2Q2x4pB012QO5i2R2x!#;{$RO5i2S2x2!s4$SO5i2T2x1!s4$TO5i2U2x0!s4$UO5!s-$;O5i2V2fk!s4$Vo").
Qed.
#[export] Hint Rewrite ranges_apart_xB_eqf : bceq.
Lemma disj_sidesB_eqf : forall fk, disj_sidesB (mkbc fk) = disj_sides fk.
Proof.
  intros fk. apply functional_extensionality; intros kn. apply functional_extensionality; intros b1. apply functional_extensionality; intros k1. apply functional_extensionality; intros n1.
  revert b1 k1 n1. induction kn as [|K rest IH]; intros; bcfe; [reflexivity|].
  cbn [disj_sidesB disj_sides]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite disj_sidesB_eqf : bceq.
Lemma disj_sides_xB_eqf : forall fk, disj_sides_xB (mkbc fk) = disj_sides_x fk.
Proof.
  intros fk. apply functional_extensionality; intros kn. apply functional_extensionality; intros b1. apply functional_extensionality; intros k1. apply functional_extensionality; intros n1.
  revert b1 k1 n1. induction kn as [|K rest IH]; intros; bcfe; [reflexivity|].
  cbn [disj_sides_xB disj_sides_x]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite disj_sides_xB_eqf : bceq.
Lemma in_sidesB_eqf : forall fk, in_sidesB (mkbc fk) = in_sides fk.
Proof.
  intros fk. apply functional_extensionality; intros D. apply functional_extensionality; intros b2. apply functional_extensionality; intros k2. apply functional_extensionality; intros n2.
  revert b2 k2 n2. induction D as [|[c m] rest IH]; intros; bcfe; [reflexivity|].
  cbn [in_sidesB in_sides]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite in_sidesB_eqf : bceq.
Lemma in_sides_xB_eqf : forall fk, in_sides_xB (mkbc fk) = in_sides_x fk.
Proof.
  intros fk. apply functional_extensionality; intros D. apply functional_extensionality; intros b2. apply functional_extensionality; intros k2. apply functional_extensionality; intros n2.
  revert b2 k2 n2. induction D as [|[c m] rest IH]; intros; bcfe; [reflexivity|].
  cbn [in_sides_xB in_sides_x]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite in_sides_xB_eqf : bceq.
Lemma mk_sprepB_eqf : forall fk, mk_sprepB (mkbc fk) = mk_sprep fk.
Proof. intros. bcfe. unfold mk_sprepB, mk_sprep. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite mk_sprepB_eqf : bceq.
Lemma ranges_apart_pB_eqf : forall fk, ranges_apart_pB (mkbc fk) = ranges_apart_p fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "#%I5p%1p%2p%3p'2g0000S10g000PO1g001mS11g011QS12g002oS13g004JS14Q13!s%$4Q!s:$>TS15i202n2pB1120i212k!s2%1S16i222b!s5%2S17i232n1!s5$3S18i242k!s5%4S19i252b!s5%5g012mS1:g006hS1;f0O1O1g014SS1<f0O1Q12Q11!t[$9Q1:Q1;f1O1f0O2Q1<f!s/&3!sI$4Q18!sI&2O1!sB$3Q1<f2!s1'4!sp'7!sM&3O1!sD&4Q1<f3!s3,3!sQ'6!sQ&4O1!sF+5Q1<f4!s5/!tO+3Q15!vA%!s^&5O1!sQ-6Q1<f5!s71!td+5!sY&6O1!sJ07Q1<f6!s933g009^S1=Q!xD$:<S1>g0166Q13O2O1S1?Q17i261D!t_$6S1@g017RS1Af7O1Q1@g00=XS1B!tI$3Q15f!u8&f2!s9$5g004hS1CQ1>!tv$4O2S1D!s?$191S1Ef9O1!sC+Q15f0Q1CQ!sI&0QmS1FQ1;f=O1f8O2S1G!sS1g00TjS1Hg00?4S1Ig00?oS1JQ1Jf3f=O2S1Kg00PRS1Lf7O1O2Q1Jf1f:O2O2Q1IQ!sQ%0f:O2Q1Lf6!sI'4!sc%MO2O2i272p0i283lo2i293hi2n2001127000120128129S1Ng00BCS1Oi2:1xn10112:000210!sR$i2;1pi2<3lo1i2=3hi1!so&;!so'<12=Q1O!sb2;00S1Pg00UGS1Q!vz'1:LS1RQ1;f:!{Z$;lS1Sf9!xl%Q1L!{s$5Q1Qg01=ES1T!sQ&f8f7Q1L!{n$!sP-7S1Un010!s#$20000!s41!tE%!wf+Q!x+@Q!wq3!s@$4!u-%>fS1Vf?O1!s;-0SOS1WQ1;fAO!wg$S1X!t@'H!wq,5f?O2f!wl&3f<O2S1Y!x:/2f<O2!~4%Jf6f?O2O2O2S1ZQ!vW'!tC/5JS1[Q1;fBO1f@f?f>!|7$1O7Q1If0Q1MO2S1\Q1Oi2>2e1!w^2>00!s}$!sw&Q!sr,=f<f;!|}$0!sr+Jf7f@!t\%]!sx$?2e2!sx2?!w<3!wJ3Oi2@2h!s]0112@!sA&A2h1!sA2A00!zl01!zl%!y{2!sE%!zL01!zL8!sE%S1^!vn+f2g01@@S1_!z:'f3O4!sE+g00XhS1`g00YFS1af8f5!#3f$bQ1O!sJ+ZeS1c!{2+0\DS1d!yX$3!#3=%eg00\dS1f!s9%f5f4O4S1gg00]DQ1eO1S1hO3S1iQ1dQ1eQ!sP+8f7O4S1j!s>36g00?QS1kO4Q1hO3O3S1lO3!u0$!tY'!sZ'j!sH$S1m!s7'g!st33Q!so0nO3!x7>1S1o!s71!s41!|z6;!|z>FQ1;f?!|F'p!}0:Q1VfA!}'-Q!|~%CO1!|V%q!|~8A!|~/>!#6702f>!|{/A!|{'r!|{5!|&&DO1fBfAf@!|v2Jf4!}b%S1s!#5V4!|v9DO1!}h$=!|v6B!sr%t!sr5!|pE!|j8!|d~!|d-u!|d,4Q1_f;O1f7f6f5!|_-Q1`Q1af:f7!|U%v!|U+!zu&<!zu,!z['7f6O4S1w!{+&x!sF3:f9O4S1y!|I4!{;1z!|+/!t5-y!s~&{!s7'w!so35!so1|!|+C}!|+?S1~Q!s%,!|84<!|8C@O1f;O2S20!|8>B!|85DO1f=O2S2!}V+!|80B!|8/?!|83?!|8/B!|8&22!|8<EO1fC!|:$!|85!#9<$23!|8KE!#:|'!|85C!sr%4!|8~!|8v25!|8,5Q1_f<!#@f$f6!|85;f8!|8$26!|83=O1Q!#7y+!zj';f:O4S27!s>39!{&028!{s/=!{s+27!{s%29Q1l!{MB2:!{M@2;Q2;i2B2z2i2C1ni2D2opi2E1ai2F1bi2G2sxi2H2loi2I1ei2J1ki2K1in011!t@$81112B1112C3112D12E12F!s1D4112G12H12C12I!s4&J12K12C!zn-!}%'8!}%C<O1f7O2S2<!}%>>!}%5@O1f9O2S2=!tD'!}%0>!}%/;!}%3;!}%/>!}%'>!}%<A!#9G'!}%5<O2S2?O2S2@!}+KAO1f<f;f:!}+6!#;2$2A!}+~!}+wB!}+,1Q1_f8!#QT&!}+57f4!}+%C!}+39!#:>44f3O4S2D!|I&EQ1|!|l/!sX$!#:S&2D!sd32!}O1F!}+CG!}+?!y1-!{D':!{DC>!zd'H!{D>@!{D5B!#:#&I!tD'!{D0@!{D'K!{>1=!{>/@!{>'J!{><CO1fAf@f?!{>6!{}$S2K!{;KCO1!|0$<!{;6A!sr%L!{;~!{;wM!{;,3Q1_f:O1!#X}$!{;59f6!{;%N!{;3;!{;56f5O4S2O!{;&P!#9F3f8O4S2Q!#C33!{51R!{p/!t5,2Q!s~&S!s7'O!|d4!so1T!{~CU!#:+@VQ!s%+1~Q1~i2L2z1n01123!#9`&L!#9`q!#\D6!}R0!#\/?_ES2Wf=f8O2S2XQ1N!zX5!yA3!#Yz>!x|+g01AZS2Yf:Q!#Yh5S2Z!#Yk$C7S2[f:!#Yf:!wS1S2\!{{3!ucNQ2X!#4%=!#Ya1`dS2]fA!#^4$!t3%!#Xm88CS2^fB!#Xh2\!#33D!s]$!#XS1]!~vTS2_!~yaS2`!~|a!v5-Af:Q!#X2/5S2a!sF-!#Wu/c^S2bf:Q1iQ!#VR&!s6%mQ!#UqB!},3c!s73d!y06!#Ut=2Wf?!xY%!#UlH2]fCf<!y1,!#T{62^fD!#Tv2s!y+HD!#Ta2!#TQTS2e!y+cf!y+n<!#TW05S2g!sF-!#TL,2bf<Q1xQ!#SM&!s6%{Q!#RlB!xn3h!s73iQ!s%+!y05<!y0@@f;!y0@B!y02Df=!y0+!#Qs72^fE!#Qn1!#Q^F!s]$!#QY0!#QIUS2j!y0ck!y0n=!#QO05S2l!sF,!#QD-2bf=Q1mQ!#Pb&!s6$!#POE!xw3m!s73nQ2n!#Oq~!#OqP2Wf<!#Ol$o!#OlJ2]f@f9!z1,>!z19A!#Nv1!#NcF!s]$!#N^0!#NNUS2p!z1cq!z1n9!#NT05S2!#7e,!#NI-2bf9Q!#N#,!s6$1xQ!#MTB!yx3s!s73tQ!y&5:!y&@>!xO%!#MOH2]fB!#4b$!u=%J!y#9C!#L_1!#LOF!s]$!#LJ0!#L:US2u!y#cv!y#n;!#L@05S2w!y#-N!y#0;Q2PQ!#K6&!s6%SQ!#JUB!xn3x!s73yQ!s%,iQ2i!#JO~S2zO3pB012FQ1=Q1?!#Lx$!xO%!$&6$!$,K$!$,B%2{!$$j%2|Q2Yf7O1Q2|Q!$$`=Q1P!v]+f2!#It5!#PA$!#|7G!#vA+Q!#Dw%!#rr1S2!#i}1!s`'!#m=+Q!#?S%!sO2S2~!s7230Q!s%+!s`&!#dq+Q!#:7$!#bm2S3!xL332Q32!#9G~!#9G%!#\W,Q!#4p$!#ZS2S33!v:8!#T|,Q!{Q%!#R52S34!s735Q!s%,0Q30!#R2~Q!za2!z^%!zd+4!#4>$O!z`%A!s+$=!s+$<!s+$C!s+$J!s+$FS36Q2^!zu$36!zuKQ2Z!zbES37!s`'!#Q6H!$'v;!#Q62Q!$'^+!#Q'5f:!#P{/6!#P{Ff:!#Px/6!#PxV!#7Y`!#7Vd!~H;!#OIH!#~1M!#}{'!#O=5f<!#O:/6!#O:Ff<!#O7/6Q!#|b~!#|bu!wC$!#6'38Q!s%+!wO5!#Mh>!#yHK!#y:'!#M\6f=!#MY/6!#MYFf=!#MV/6Q!#wy~!#wyuQ1QQ!#9f49Q39!#L/~!#L/Q!#tlK!#t^'!#Kx6f9!#Ku/6!#KuFf9!#Kr/6Q!#sB~!#sBu!xM$3!#5;C!#JH>!#pkK!#p]'!#J<6f;!#J9/6!#J9Ff;!#J6/6Q!#oJ~!#oJu!wC$!#A+3:Q!s%,8Q38!#A+~Q2zO3i2M1opB012MQ1=g00e:S3;Q3;Q15i2N3negpB112Ni2O3pos!s3$OS3<Q2b!#@s$<!#@s9!#@<~Q!#hSb!x&e!{4&!#h<8f2!#h4%2Q1Qf2!#h1%2!zJ>1!s4?!vg6!#?`j!#f6b!vgl!#ew8f4!#et%!vg$4!#eq%!vg\S3=Q!s%+!vs5!#?+j!#cyb!vsl!#cb8f5!#c_%!vs$5!#c\%!vs^>Q3>!#>P~!#>P}!#aab!wql!#aJ8f1!#aG%!wq$1!#aD%!#3On!#=tj!#_Ib!vgl!#_28f3!#_/%!vg$3!#_+%!{Z^?Q!s%,=Q3=!#WF~!#WF5C!#W7+IS3@Q2]!#<|$@!#<|~!#<|6f9!yY$!#=#~!#=#H!#}'2!uf6!#;{ff!$M<$!#;~~!#;~H!#yj33AQ!s%+1!#:zwf<f=O!#:}~!#:}J!#vT33BQ3B!#9y~!#9yyf8!};$!#9|~!#9|H!#s;2!uf6!#8xff:!};$!#8{~!#8{H!#oz33CQ!s%,AQ3A!#7w~!#7w+M!#h?,4Q!#ob%3!s+$4!s+$5S3DQ2[!#8+$D!#gwPf2!$:F96!#;>=!$m'T!$77f!#7dc!$2^f!#6Q4EQ!s%+1!#6QQ!$-5f!#5>4FQ3F!#5>~!#5>S!$%af!#4'c!#}5f!~p5GQ!s%,EQ3E!#Ci~!#Ci8D!#Ci+HQ2W!~c%H!~cA!}mHf5!xE%!$Gde!$Fb_!tV&!#3H~!#3HGf7!#FD$!#3KwIQ!s%+1!#3KMf8!#;r$!#3NwJQ3J!#3N~!#3NOf4!$'m$!#3Q~!#3QFf6!#Bl$!#3TwKQ!s%,IQ3I!#?F~!#?F,g00Ff!up$3Q!$X\$!s-$1!wgPQ!$=t4!$]l'YQ!%0W09!$f100!$8X$!%0W&2?O2O!%0:7!#48d!uH%2Yf9Q1S!$;x&!%/[-Q2[f9f7f6!#AI&!sF-7!#AI?2tQ!$5K8!|M~!|M27!wd>Wf;f6!$<_?=O!$<_0?f8!$Ou+!$c$/=!$kF-!%5l12f:!$c--=!$c-$Q!#r/3Q2^f@!#qV%!$b~4!$lC%!x43!$=R5@f;f:f9!$bv5>!sj9!#rO~!#rOe!vD&Af8Q1_f7!%>>&O!$7],!$bs$6f3O2O1!$=a/8!$aB23f2O4S3LQ1hO3Q2T!$={'8Q!$bx'3L!s\31!$ax-!$>FN!#6W12d!s%-yQ2y!#5#~O2!$k]%7!%CS$0h6!s1$6Q!%:a$!s=&1DU!s='W!sT/i\!s='c!s=/k;!s='[!s=/oo!s='R!t&/F:!s=%g01G^!s?/I@!sV'!#Bv$:!sC&!$B~$!xQ%f0O8Q1<!$VO$!s;/O3ei2P2x5pB012PO5i2Q2x4!s4$QO5i2R2x!#7q$RO5i2S2x2!s4$SO5i2T2x1!s4$TO5i2U2x0!s4$UO!st%:O5i2V2fk!s4$Vo").
Qed.
#[export] Hint Rewrite ranges_apart_pB_eqf : bceq.

Fixpoint coeffs_divkB (bc : bctx) (m : Z) (ts : list (Z * expr)) : bool :=
  match ts with
  | [] => true
  | (k, a) :: rest => ((Z.eqb (k mod m) 0 || Z.eqb ((k * 2 ^ ealignB bc a) mod m) 0) && coeffs_divkB bc m rest)%bool
  end.

Definition lin_lowbits_knB (bc : bctx) (e : expr) (k : Z) : option Z :=
  let l := lin_of e in
  if coeffs_divkB bc (2 ^ k) (snd l) then Some ((fst l) mod 2 ^ k)%Z
  else pageup_low e (2 ^ k).

Definition lin_nowrap_lB (bc : bctx) (c : Z) (ts : list (Z * expr)) : bool :=
  match lin_range (erangeB bc) c ts with
  | Some (lo, hi) => (Z.leb 0 lo && Z.ltb hi two64)%bool
  | None => false
  end.

Definition mkSrlB (bc : bctx) (a : expr) (s : Z) : expr :=
  let l := lin_of a in
  let m := (2 ^ s)%Z in
  if (negb (lin_trivial l) && coeffs_div m (snd l) && lin_nowrapB bc a)%bool
  then unlin ((fst l / m)%Z, ldiv_terms m (snd l))
  else

    match (if (negb (lin_trivial l) && lin_nowrapB bc a)%bool then lsplit_divc m (snd l) else ([], [])) with
    | ((_ :: _) as dts, (_ :: _) as rts) =>
        match (if lin_nowrap_lB bc (fst l) rts then erangeB bc (unlin (fst l, rts)) else None) with
        | Some (lo, hi) =>
            if Z.eqb (lo / m) (hi / m) then unlin ((lo / m)%Z, ldiv_terms m dts)
            else mkAlu ALU_SRL a (ELit s)
        | None => mkAlu ALU_SRL a (ELit s)
        end
    | _ => mkAlu ALU_SRL a (ELit s)
    end.

Fixpoint lowbitsB (bc : bctx) (e : expr) (j : Z) {struct e} : option Z :=
  let m := (2 ^ j)%Z in
  let dflt := if Z.leb j (ealignB bc e) then Some 0%Z else lin_lowbits_knB bc e j in
  match e with
  | ELit z => Some ((z mod two64) mod m)%Z
  | EAlu ALU_AND a (ELit c) =>
      if Z.eqb ((c mod two64) mod m) 0 then Some 0%Z else
      match lowbitsB bc a j with Some v => Some (Z.land v ((c mod two64) mod m)) | None => dflt end
  | EAlu ALU_OR a (ELit c) =>
      match lowbitsB bc a j with Some v => Some (Z.lor v ((c mod two64) mod m)) | None => dflt end
  | EAlu ALU_XOR a (ELit c) =>
      match lowbitsB bc a j with Some v => Some (Z.lxor v ((c mod two64) mod m)) | None => dflt end
  | EAlu ALU_ADD a b =>
      match lowbitsB bc a j, lowbitsB bc b j with Some x, Some y => Some ((x + y) mod m)%Z | _, _ => dflt end
  | EAlu ALU_SUB a b =>
      match lowbitsB bc a j, lowbitsB bc b j with Some x, Some y => Some ((x - y) mod m)%Z | _, _ => dflt end
  | EMd M_MUL (ELit c) a =>
      if Z.eqb ((c mod two64) mod m) 0 then Some 0%Z else
      match lowbitsB bc a j with Some v => Some ((c * v) mod m)%Z | None => dflt end
  | _ => dflt
  end.

Fixpoint lsplit_divB (bc : bctx) (m : Z) (ts : list (Z * expr)) : list (Z * expr) * list (Z * expr) :=
  match ts with
  | [] => ([], [])
  | (k, a) :: rest =>
      let (d, r) := lsplit_divB bc m rest in
      if (Z.eqb (k mod m) 0 || Z.eqb ((k * 2 ^ ealignB bc a) mod m) 0)%bool then ((k, a) :: d, r) else (d, (k, a) :: r)
  end.

Definition and_high_splitB (bc : bctx) (bk : expr) (j c : Z) (dts rts : list (Z * expr)) : expr :=
  let m := (2 ^ j)%Z in
  let cA := (c - c mod m)%Z in
  let r := unlin ((c mod m)%Z, rts) in
  match erangeB bc r with
  | Some (lo, hi) =>
      if Z.eqb (lo / m) (hi / m) then unlin ((cA + (lo / m) * m)%Z, dts)
      else mkAlu ALU_ADD (unlin (cA, dts)) (mkAlu ALU_AND r bk)
  | None => mkAlu ALU_ADD (unlin (cA, dts)) (mkAlu ALU_AND r bk)
  end.

Definition and_low_splitB (bc : bctx) (bk : expr) (j c : Z) (rts : list (Z * expr)) : expr :=
  let m := (2 ^ j)%Z in
  let r := unlin ((c mod m)%Z, rts) in
  match erangeB bc r with
  | Some (lo, hi) =>
      if Z.eqb (lo / m) (hi / m) then unlin ((c mod m - (lo / m) * m)%Z, rts)
      else mkAlu ALU_AND r bk
  | None => mkAlu ALU_AND r bk
  end.

Definition narrow_maskB (bc : bctx) (a : expr) (k' : Z) : option Z :=
  let i := ctz64 k' in
  let m := (k' + 2 ^ i)%Z in
  let j := Z.log2 m in
  if (Z.ltb 0 k' && Z.eqb m (2 ^ j) && Z.ltb j 64)%bool then
    match xhiB bc a with
    | Some h => if Z.ltb h (2 ^ j) then Some (two64 - 2 ^ i)%Z else None
    | None => None
    end
  else None.

Definition mkAnd0B (bc : bctx) (a b : expr) : expr :=
  match b with
  | ELit k =>
      let k' := (k mod two64)%Z in
      let j := Z.log2 (two64 - k') in
      if (Z.eqb (two64 - k') (2 ^ j) && Z.ltb j 64)%bool then

        (if Z.leb j (ealignB bc a) then a
         else let l := lin_of a in
              if (negb (lin_trivial l) && coeffs_divkB bc (2 ^ j) (snd l))%bool
              then unlin ((fst l - (fst l) mod 2 ^ j)%Z, snd l)
              else
                match (if lin_trivial l then ([], snd l) else lsplit_divB bc (2 ^ j) (snd l)) with
                | ((_ :: _) as dts, (_ :: _) as rts) => and_high_splitB bc b j (fst l) dts rts
                | _ =>
                       mkMd M_MUL (ELit (2 ^ j)%Z) (mkSrlB bc a j)
                end)
      else
        let j2 := Z.log2 (k' + 1) in
        if (Z.eqb (k' + 1) (2 ^ j2) && Z.ltb j2 64)%bool then

          (if Z.leb j2 (ealignB bc a) then ELit 0
           else match lowbitsB bc a j2 with
           | Some v => ELit v
           | None =>
           if lin_trivial (lin_of a) then mkAlu ALU_AND a b
           else match lin_lowbits_knB bc a j2 with
                | Some v => ELit v
                | None =>
                    match lsplit_divB bc (2 ^ j2) (snd (lin_of a)) with
                    | (_ :: _, (_ :: _) as rts) => and_low_splitB bc b j2 (fst (lin_of a)) rts
                    | _ => mkAlu ALU_AND a b
                    end
                end
           end)
        else
          let j3 := (Z.log2 k' + 1)%Z in
          if (Z.ltb 0 k' && Z.leb j3 64 && negb (lin_trivial (lin_of a)))%bool then
            match lin_lowbits_knB bc a j3 with
            | Some v => ELit (Z.land v k')
            | None => mkAlu ALU_AND a b
            end
          else mkAlu ALU_AND a b
  | _ => mkAlu ALU_AND a b
  end.

Definition mkAndB (bc : bctx) (a b : expr) : expr :=
  match b with
  | ELit k =>
      match narrow_maskB bc a (k mod two64)%Z with
      | Some m => mkAnd0B bc a (ELit m)
      | None => mkAnd0B bc a b
      end
  | _ => mkAnd0B bc a b
  end.

Definition mkAndKB (bc : bctx) (a b : expr) : expr :=
  match a, b with
  | EAlu ALU_AND x (ELit m1), ELit k => mkAndB bc x (ELit (Z.land (m1 mod two64) (k mod two64))%Z)
  | EMd M_MUL (ELit m) (EAlu ALU_SRL x (ELit i)), ELit k =>

      let i' := ((i mod two64) mod 64)%Z in
      if Z.eqb (m mod two64) (2 ^ i') then mkAndB bc x (ELit (Z.land (two64 - 2 ^ i') (k mod two64))%Z)
      else mkAndB bc a b
  | _, _ => mkAndB bc a b
  end.

Definition or_disjointB (bc : bctx) (a b : expr) : bool :=
  match erangeB bc b with
  | Some (lo, hi) => (Z.leb 0 lo && Z.ltb hi (2 ^ (ealignB bc a)))%bool
  | None => false
  end.

Definition mkOrB (bc : bctx) (a b : expr) : expr :=
  match is_lit a, is_lit b with
  | Some x, Some y => ELit (zalu ALU_OR x y)
  | _, _ =>
      if or_disjointB bc a b then mkAlu ALU_ADD a b
      else if or_disjointB bc b a then mkAlu ALU_ADD a b
      else
           match b with
           | ELit c => mkAlu ALU_ADD (mkAndKB bc a (ELit (Z.lnot (c mod two64)))) (ELit c)
           | _ => match a with
                  | ELit c => mkAlu ALU_ADD (mkAndKB bc b (ELit (Z.lnot (c mod two64)))) (ELit c)
                  | _ => EAlu ALU_OR a b
                  end
           end
  end.

Fixpoint conc_tryB (bc : bctx) (e : expr) (cands : list expr) : option Z :=
  match cands with
  | [] => None
  | s :: rest =>
      if closedb s then conc_tryB bc e rest else
      if negb (evalS_def s e) then conc_tryB bc e rest else
      match erangeB bc s with
      | Some (lo, hi) =>
          if Z.leb (hi - lo) conc_limit then
            match evalS s (wrap64 lo) e with
            | Some v =>
                if (if Z.ltb hi lo then true
                     else if probeS s e v hi then probeS s e v (lo + (hi - lo) / 2)%Z else false) then
                  if all_eval_toS s e v lo (Z.to_nat (hi - lo + 1)) then Some v
                  else conc_tryB bc e rest
                else conc_tryB bc e rest
            | None => conc_tryB bc e rest
            end
          else conc_tryB bc e rest
      | None => conc_tryB bc e rest
      end
  end.

Definition concretizeB (bc : bctx) (e : expr) : option Z :=
  if closedb e then eval_closed e else conc_tryB bc e (nubE (subexprs e)).

Definition foldKB (bc : bctx) (e : expr) : expr :=
  match e with
  | ELit _ => e
  | _ => match erangeB bc e with
         | Some (lo, hi) => if Z.eqb lo hi then ELit lo
                            else match concretizeB bc e with Some v => ELit v | None => e end
         | None => match concretizeB bc e with Some v => ELit v | None => e end
         end
  end.

Definition lin_branchB (bc : bctx) (c : branch_cond) (a b : expr) : option bool :=
  let ltu := if lin_ge0B bc [(b, (-1)%Z)] [(a, 0%Z)] then Some true
             else if lin_ge0B bc [(a, 0%Z)] [(b, 0%Z)] then Some false else None in
  match c with
  | BC_LTU => ltu
  | BC_GEU => option_map negb ltu
  | BC_LT | BC_GE =>
      match erangeB bc a, erangeB bc b with
      | Some (_, ah), Some (_, bh) =>
          if (Z.ltb ah (2 ^ 63) && Z.ltb bh (2 ^ 63))%bool
          then match c with BC_LT => ltu | _ => option_map negb ltu end
          else None
      | _, _ => None
      end
  | BC_EQ | BC_NE =>

      if (lin_ge0B bc [(b, (-1)%Z)] [(a, 0%Z)] || lin_ge0B bc [(a, (-1)%Z)] [(b, 0%Z)])%bool
      then Some (match c with BC_EQ => false | _ => true end)
      else

      if (if lin_ge0B bc [(a, 0%Z)] [(b, 0%Z)] then lin_ge0B bc [(b, 0%Z)] [(a, 0%Z)] else false)
      then Some (match c with BC_EQ => true | _ => false end)
      else None
  end.

Definition decide_branchB (bc : bctx) (c : branch_cond) (a b : expr) : option bool :=
  match a, b with
  | ELit x, ELit y => Some (lit_branch c x y)
  | _, _ =>
      if expr_eqb a b then Some (cond_on_eq c)
      else match diff_branch c a b with
           | Some t => Some t
           | None =>
             match (match erangeB bc a, erangeB bc b with
                    | Some (al, ah), Some (bl, bh) => range_branch c al ah bl bh
                    | _, _ => None
                    end) with
             | Some t => Some t
             | None => lin_branchB bc c a b
             end
           end
  end.

Definition mkSltB (bc : bctx) (c : branch_cond) (op : aluop) (a b : expr) : expr :=
  match a, b with
  | ELit _, ELit _ => mkAlu op a b
  | _, _ => match decide_branchB bc c a b with
            | Some true => ELit 1
            | Some false => ELit 0
            | None => mkAlu op a b
            end
  end.

Definition mkAluK0B (bc : bctx) (op : aluop) (a b : expr) : expr :=
  match op with
  | ALU_SLTU => mkSltB bc BC_LTU ALU_SLTU a b
  | ALU_SLT => mkSltB bc BC_LT ALU_SLT a b
  | ALU_AND => match a, b with
               | ELit _, ELit _ => mkAndB bc a b
               | ELit _, _ => mkAndKB bc b a
               | _, _ => mkAndKB bc a b
               end
  | ALU_OR => if expr_eqb a b then a else mkOrB bc a b
  | ALU_XOR => if expr_eqb a b then ELit 0 else match is_lit a, b with
               | None, ELit k => if Z.eqb (k mod two64) (two64 - 1) then mkAlu ALU_SUB (ELit (two64 - 1)) a
                                else mkAlu op a b
               | _, _ => mkAlu op a b
               end
  | ALU_SRL => match is_lit a, shamt_of b 6 with
               | None, Some s => mkSrlB bc a s
               | _, _ => mkAlu op a b
               end
  | _ => mkAlu op a b
  end.

Definition mkAluKB (bc : bctx) (op : aluop) (a b : expr) : expr :=
  foldKB bc (mkAluK0B bc op a b).

Definition mkMdKB (bc : bctx) (op : mulop) (a b : expr) : expr :=
  match is_lit a, op, b with
  | None, M_REMU, ELit m =>
      match pow2_log m with
      | Some k => mkAluKB bc ALU_AND a (ELit (2 ^ k - 1))
      | None => mkMd op a b
      end
  | None, M_DIVU, ELit m =>
      match pow2_log m with
      | Some k => mkAluKB bc ALU_SRL a (ELit k)
      | None => mkMd op a b
      end
  | _, _, _ => mkMd op a b
  end.

Definition zband32B (bc : bctx) (d : expr) : bool :=
  let l := lin_of d in
  match lin_range (erangeB bc) (fst l) (snd l) with
  | Some (lo, hi) => (Z.ltb (- 2 ^ 31) lo && Z.ltb hi (2 ^ 31))%bool
  | None => false
  end.

Definition mkAluwK0B (bc : bctx) (op : aluop) (a b : expr) : expr :=
  match op with
  | ALU_ADD | ALU_SUB =>
      let d := mkAlu op a b in
      match is_lit d with
      | Some v => ELit (zsx32 v)
      | None => match erangeB bc d with
                | Some (lo, hi) => if sx32_stable lo hi then d else if zband32B bc d then d else mkAluw op a b
                | None => if zband32B bc d then d else mkAluw op a b
                end
      end
  | _ => mkAluw op a b
  end.

Definition mkAluwKB (bc : bctx) (op : aluop) (a b : expr) : expr :=
  foldKB bc (mkAluwK0B bc op a b).

Definition extK0B (bc : bctx) (v : expr) : expr :=
  match v with
  | EExt sx O n e =>
      if Nat.leb n 7 then
        match erangeB bc e with
        | Some (lo, hi) => if Z.ltb hi (if sx then 2 ^ (8 * Z.of_nat n) / 2 else 2 ^ (8 * Z.of_nat n)) then e else v
        | None => v
        end
      else v
  | _ => v
  end.

Definition extKB (bc : bctx) (v : expr) : expr := foldKB bc (extK0B bc v).

Definition flat_scB (bc : bctx) (a : saddr) (n : nat) : list sidecond :=
  match base_rangeB bc (a_base a) with
  | Some (lo, hi) =>
      if (Z.leb 0 (lo + a_off a) && Z.leb (hi + a_off a + Z.of_nat n) (2 ^ 64))%bool
      then [] else [SCFlat a (elen n)]
  | None => [SCFlat a (elen n)]
  end.

Fixpoint wr_coveredB (bc : bctx) (kn : list kentry) (a : saddr) (n : nat) : bool :=
  match kn with
  | [] => false
  | KWr (SA kb kk) len :: rest =>
      if (if (expr_eqb (a_base a) kb && Z.leb kk (a_off a))%bool
          then match xloB bc len with Some l => Z.leb (a_off a + Z.of_nat n) (kk + l) | None => false end
          else false)
      then true
      else if xinsideB bc (a_base a) (a_off a) (ELit (Z.of_nat n)) kb kk len then true
      else wr_coveredB bc rest a n
  | _ :: rest => wr_coveredB bc rest a n
  end.

Definition storeok_scB (bc : bctx) (a : saddr) (n : nat) : list sidecond :=
  if wr_coveredB bc (bc_fk bc) a n then [] else [SCStoreOk a n].

Definition conc_exprB (bc : bctx) (e : expr) : expr :=
  match e with
  | ELit _ => e
  | _ => match concretizeB bc e with Some v => ELit v | None => e end
  end.

Definition enum_branchB (bc : bctx) (c : branch_cond) (a b : expr) : option bool :=
  let '(e, pos) := cond_probe c a b in
  match concretizeB bc e with
  | Some v => let z := Z.eqb (v mod two64) 0 in Some (if pos then negb z else z)
  | None => None
  end.

Definition to_saddrKB (bc : bctx) (e : expr) (imm : Z) : saddr :=
  match split_lit e with
  | (ELit _, _) => to_saddr e imm
  | _ => match concretizeB bc (mkAlu ALU_ADD e (ELit imm)) with
         | Some v => SA (ELit 0) v
         | None => to_saddr e imm
         end
  end.

Definition amo_alignedbB (bc : bctx) (e : expr) (wd : awidth) : bool :=
  match lin_lowbits_knB bc e (match wd with AW => 2 | AD => 3 end) with
  | Some r => Z.eqb r 0
  | None => false
  end.

Definition amo_newvalB (bc : bctx) (wd : awidth) (aop : option aluop) (old src : expr) : expr :=
  match aop with
  | None => src
  | Some o => match wd with AW => mkAluwKB bc o old src | AD => mkAluKB bc o old src end
  end.

Fixpoint log_lookupB (bc : bctx) (log : list sentry) (rb : expr) (rk : Z) (n : nat) (sx : bool)
         (hints : list bool) (acc : list sidecond) : lres :=
  match log with
  | [] => LMiss acc hints
  | SE (SA kb kk) w v :: rest =>
      match rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w) with
      | RInside d => LHit (mkExt sx (Z.to_nat d) n v) acc hints
      | RDisjoint => log_lookupB bc rest rb rk n sx hints acc
      | RPartial => match log_bytes_lit log rb rk n with
                    | Some bs => LHit (lit_of_bytes sx n bs) acc hints
                    | None => LStuck
                    end
      | RUnknown =>
          if ranges_apartB bc rb rk (Z.of_nat n) kb kk (Z.of_nat w)
          then log_lookupB bc rest rb rk n sx hints acc
          else
          match hints with
          | false :: _ => LStuck
          | _ => log_lookupB bc rest rb rk n sx (tl hints)
                   (SCDisj (SA rb rk) (elen n) (SA kb kk) (elen w) :: acc)
          end
      end
  end.

Fixpoint know_lookupA0B (bc : bctx) (segs : list Segment) (kn : list kentry) (rb : expr) (rk : Z)
         (n : nat) (sx : bool) (hints : list bool) (acc : list sidecond) : lres :=
  let know_lookup := know_lookupA0B bc in
  match kn with
  | [] => LMiss acc hints
  | K :: rest =>
      match K with
      | KWord (SA kb kk) w v =>
          match rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w) with
          | RInside d => LHit (mkExt sx (Z.to_nat d) n v) acc hints
          | _ => know_lookup segs rest rb rk n sx hints acc
          end
      | KZero (SA kb kk) len =>
          match len with
          | ELit l0 =>
              match rel_lit rb rk (Z.of_nat n) kb kk (l0 mod 2^64)%Z with
              | RInside _ => LHit (ELit 0) acc hints
              | RDisjoint | RPartial => know_lookup segs rest rb rk n sx hints acc
              | RUnknown =>

                  if xinsideB bc rb rk (elen n) kb kk len then LHit (ELit 0) acc hints else
                  match hints with
                  | true :: hs => LHit (ELit 0) (SCInside (SA rb rk) (elen n) (SA kb kk) len :: acc) hs
                  | false :: hs => know_lookup segs rest rb rk n sx hs acc
                  | [] => know_lookup segs rest rb rk n sx [] acc
                  end
              end
          | _ =>
              if xinsideB bc rb rk (elen n) kb kk len then LHit (ELit 0) acc hints else
              match hints with
              | true :: hs => LHit (ELit 0) (SCInside (SA rb rk) (elen n) (SA kb kk) len :: acc) hs
              | false :: hs => know_lookup segs rest rb rk n sx hs acc
              | [] => know_lookup segs rest rb rk n sx [] acc
              end
          end
      | KFill (SA kb kk) len c =>

          let hit := fill_lit sx n c in
          match len with
          | ELit l0 =>
              match rel_lit rb rk (Z.of_nat n) kb kk (l0 mod 2^64)%Z with
              | RInside _ => LHit hit acc hints
              | RDisjoint | RPartial => know_lookup segs rest rb rk n sx hints acc
              | RUnknown =>
                  if xinsideB bc rb rk (elen n) kb kk len then LHit hit acc hints else
                  match hints with
                  | true :: hs => LHit hit (SCInside (SA rb rk) (elen n) (SA kb kk) len :: acc) hs
                  | false :: hs => know_lookup segs rest rb rk n sx hs acc
                  | [] => know_lookup segs rest rb rk n sx [] acc
                  end
              end
          | _ =>
              if xinsideB bc rb rk (elen n) kb kk len then LHit hit acc hints else
              match hints with
              | true :: hs => LHit hit (SCInside (SA rb rk) (elen n) (SA kb kk) len :: acc) hs
              | false :: hs => know_lookup segs rest rb rk n sx hs acc
              | [] => know_lookup segs rest rb rk n sx [] acc
              end
          end
      | KUnk _ _ => know_lookup segs rest rb rk n sx hints acc
      | KBlob (SA kb kk) len k =>
          if expr_eqb rb kb then

            if Z.leb kk rk then
              match len with
              | ELit l0 =>
                  if Z.leb (rk + Z.of_nat n) (kk + (l0 mod 2^64)%Z)
                  then LHit (EBlob sx k (rk - kk) n) acc hints
                  else if Z.leb (kk + (l0 mod 2^64)%Z) rk then know_lookup segs rest rb rk n sx hints acc
                  else LStuck
              | _ =>

                  if match erangeB bc len with
                     | Some (lo, _) => Z.leb (rk + Z.of_nat n) (kk + lo)
                     | None => false
                     end
                  then LHit (EBlob sx k (rk - kk) n) acc hints
                  else
                  match hints with
                  | true :: hs => LHit (EBlob sx k (rk - kk) n)
                                    (SCInside (SA rb rk) (elen n) (SA kb kk) len :: acc) hs
                  | false :: hs => know_lookup segs rest rb rk n sx hs acc
                  | [] => know_lookup segs rest rb rk n sx [] acc
                  end
              end
            else know_lookup segs rest rb rk n sx hints acc
          else know_lookup segs rest rb rk n sx hints acc
      | KImg lo hi =>
          match rb with
          | ELit 0 =>
              if (Z.leb lo rk && Z.leb (rk + Z.of_nat n) hi)%bool then
                match img_bytes segs rk n with
                | Some bs => LHit (lit_of_bytes sx n bs) acc hints
                | None => LStuck
                end
              else know_lookup segs rest rb rk n sx hints acc
          | _ => know_lookup segs rest rb rk n sx hints acc
          end
      | KAlign _ _ => know_lookup segs rest rb rk n sx hints acc
      | KRange _ _ _ => know_lookup segs rest rb rk n sx hints acc
      | KWr _ _ => know_lookup segs rest rb rk n sx hints acc
      | KDisj _ _ _ _ => know_lookup segs rest rb rk n sx hints acc
      end
  end.

Definition know_lookupAB (bc : bctx) (segs : list Segment) (kn : list kentry) (rb : expr) (rk : Z)
         (n : nat) (sx : bool) (hints : list bool) (acc : list sidecond) : lres :=
  match know_lookupA0B bc segs kn rb rk n sx hints acc with
  | LMiss acc' hints' =>
      match know_bytes_lit segs kn rb rk n with
      | Some bs => LHit (lit_of_bytes sx n bs) acc' hints'
      | None => LMiss acc' hints'
      end
  | r => r
  end.

Definition sym_readB (segs : list Segment) (ss : sym_state) (bc : bctx) (scr : scripts)
           (a : saddr) (n : nat) (sx' : bool)
  : option (expr * list sidecond * scripts * nat) :=
  match log_lookupB bc (s_log ss) (a_base a) (a_off a) n sx' (sc_hints scr) [] with
  | LStuck => None
  | LHit v scs hints =>
      Some (extKB bc v, flat_scB bc a n ++ scs, SCR (sc_dirs scr) (sc_reads scr) hints, s_next ss)
  | LMiss scs hints =>
      match know_lookupAB bc segs (s_know ss) (a_base a) (a_off a) n sx' hints scs with
      | LStuck => None
      | LHit v scs' hints' =>
          Some (extKB bc v, flat_scB bc a n ++ scs', SCR (sc_dirs scr) (sc_reads scr) hints', s_next ss)
      | LMiss scs' hints' =>

          let i := s_next ss in
          let rv := match sc_reads scr with [] => EVar i | e :: _ => e end in
          let reads' := match sc_reads scr with [] => [] | _ :: t => t end in
          Some (rv, flat_scB bc a n ++ SCReadBase a n sx' rv :: scs', SCR (sc_dirs scr) reads' hints', S i)
      end
  end.

Definition sym_stepB (bc : bctx) (segs : list Segment) (i : instr) (ss : sym_state) (scr : scripts) : stepres :=
  let g r := sr_get (s_regs ss) r in
  let p := s_pc ss in
  match i with
  | OpImm op rd rs imm => SOk (sset ss rd (mkAluKB bc op (g rs) (ELit (bv_signed imm))) (p + 4)) [] scr
  | ShiftImm op rd rs sh => SOk (sset ss rd (mkAluKB bc op (g rs) (ELit (bv_unsigned sh))) (p + 4)) [] scr
  | Op op rd rs1 rs2 => SOk (sset ss rd (mkAluKB bc op (g rs1) (g rs2)) (p + 4)) [] scr
  | OpImm32 rd rs imm => SOk (sset ss rd (mkAluwKB bc ALU_ADD (g rs) (ELit (bv_signed imm))) (p + 4)) [] scr
  | ShiftImm32 op rd rs sh => SOk (sset ss rd (mkAluw op (g rs) (ELit (bv_unsigned sh))) (p + 4)) [] scr
  | Op32 op rd rs1 rs2 => SOk (sset ss rd (mkAluwKB bc op (g rs1) (g rs2)) (p + 4)) [] scr
  | Mul op rd rs1 rs2 => SOk (sset ss rd (mkMdKB bc op (g rs1) (g rs2)) (p + 4)) [] scr
  | Mul32 op rd rs1 rs2 => SOk (sset ss rd (mkMdw op (g rs1) (g rs2)) (p + 4)) [] scr
  | Lui rd imm => SOk (sset ss rd (ELit (bv_unsigned (Z_to_bv 64 (Z.shiftl (bv_signed imm) 12)))) (p + 4)) [] scr
  | Auipc rd imm => SOk (sset ss rd (ELit (bv_unsigned (Z_to_bv 64 (Z.shiftl (bv_signed imm) 12 + p)))) (p + 4)) [] scr
  | Jal rd imm => SOk (sset ss rd (ELit (p + 4)) (bv_unsigned (Z_to_bv 64 (p + bv_signed imm)))) [] scr
  | Jalr rd rs1 imm =>
      match conc_exprB bc (g rs1) with
      | ELit z => SOk (sset ss rd (ELit (p + 4)) (Z.land (bv_wrap 64 z + bv_signed imm) (-2) mod 2^64)) [] scr
      | _ => SStop
      end
  | Branch c rs1 rs2 imm =>
      let tk := bv_unsigned (Z_to_bv 64 (p + bv_signed imm)) in
      let a := g rs1 in let b := g rs2 in
      match match decide_branchB bc c a b with
            | Some t => Some t
            | None => match decide_branchB bc c (conc_exprB bc a) (conc_exprB bc b) with
                      | Some t => Some t
                      | None => enum_branchB bc c a b
                      end
            end with
      | Some t => SOk (sjump ss (if t then tk else p + 4)) [] scr
      | None =>
          match sc_dirs scr with
          | [] => SStop
          | t :: dirs' =>
              SOk (sjump ss (if t then tk else p + 4)) [SCBr t c a b]
                  (SCR dirs' (sc_reads scr) (sc_hints scr))
          end
      end
  | Fence _ _ _ _ _ => SOk (sjump ss (p + 4)) [] scr
  | FenceI _ _ _ => SOk (sjump ss (p + 4)) [] scr
  | Load sz sx rd rs imm =>
      let n := msize_bytes sz in

      let sx' := match sz with SZ8 => false | _ => sx end in
      let a := to_saddrKB bc (g rs) (bv_signed imm) in
      match sym_readB segs ss bc scr a n sx' with
      | None => SStop
      | Some (v, scs, scr', nx') =>
          SOk (SSR (p + 4) (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) v)
                   (s_log ss) (s_know ss) nx' (s_resv ss)) scs scr'
      end
  | Store sz rs1 rs2 imm =>
      let n := msize_bytes sz in
      let a := to_saddrKB bc (g rs1) (bv_signed imm) in
      match resv_inval (s_resv ss) a with
      | None => SStop
      | Some r' =>
          SOk (SSR (p + 4) (s_regs ss) (SE a n (g rs2) :: s_log ss) (s_know ss) (s_next ss) r')
              (flat_scB bc a n ++ storeok_scB bc a n) scr
      end

  | Lr wd _ _ rd rs =>
      let n := msize_bytes (amo_sz wd) in
      let e := g rs in
      if amo_alignedbB bc e wd then
        let a := to_saddrKB bc e 0 in
        match sym_readB segs ss bc scr a n (amo_sx wd) with
        | None => SStop
        | Some (v, scs, scr', nx') =>
            SOk (SSR (p + 4) (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) v)
                     (s_log ss) (s_know ss) nx' (Some a)) scs scr'
        end
      else SStop
  | Sc wd _ _ rd rs1 rs2 =>
      let n := msize_bytes (amo_sz wd) in
      let e := g rs1 in
      if amo_alignedbB bc e wd then
        let a := to_saddrKB bc e 0 in
        match s_resv ss with
        | Some r =>
            if saddr_eqb r a then
              SOk (SSR (p + 4) (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) (ELit 0))
                       (SE a n (g rs2) :: s_log ss) (s_know ss) (s_next ss) None)
                  (flat_scB bc a n ++ storeok_scB bc a n) scr
            else SStop
        | None => SStop
        end
      else SStop
  | Amo op wd _ _ rd rs1 rs2 =>
      match amo_aluop op with
      | None => SStop
      | Some aop =>
          let n := msize_bytes (amo_sz wd) in
          let e := g rs1 in
          if amo_alignedbB bc e wd then
            let a := to_saddrKB bc e 0 in
            match resv_inval (s_resv ss) a with
            | None => SStop
            | Some r' =>
                match sym_readB segs ss bc scr a n (amo_sx wd) with
                | None => SStop
                | Some (vold, scs, scr', nx') =>
                    SOk (SSR (p + 4) (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) vold)
                             (SE a n (amo_newvalB bc wd aop vold (g rs2)) :: s_log ss) (s_know ss) nx' r')
                        (scs ++ storeok_scB bc a n) scr'
                end
            end
          else SStop
      end
  | _ => SStop
  end.

Definition know_lookupB (segs : list Segment) (bc : bctx) (rb : expr) (rk : Z)
         (n : nat) (sx : bool) (hints : list bool) (acc : list sidecond) : lres :=
  know_lookupAB bc segs (bc_fk bc) rb rk n sx hints acc.

Local Open Scope Z_scope.

Definition gran (a : Z) : Z := Z.shiftr a 12.
Definition is_lit0 (e : expr) : bool := match e with ELit 0 => true | _ => false end.

Definition lit0_extent (K : kentry) : option (Z * Z) :=
  match K with
  | KWord (SA (ELit 0) kk) w _ => Some (kk, kk + Z.of_nat w)
  | KZero (SA (ELit 0) kk) (ELit l0) => Some (kk, kk + zmod64 l0)
  | KFill (SA (ELit 0) kk) (ELit l0) _ => Some (kk, kk + zmod64 l0)
  | KBlob (SA (ELit 0) kk) (ELit l0) _ => Some (kk, kk + zmod64 l0)
  | KImg lo hi => Some (lo, hi)
  | _ => None
  end.

Definition ext_fits (s e : Z) : bool := if Z.ltb s e then Z.leb (gran (e - 1) - gran s) 1 else false.
Definition ext_has (s e g : Z) : bool := if Z.eqb g (gran s) then true else Z.eqb g (gran (e - 1)).

Definition kx_wide0 (K : kentry) : bool :=
  match lit0_extent K with
  | Some (s, e) => negb (ext_fits s e)
  | None =>
      match K with
      | KZero (SA kb _) _ | KFill (SA kb _) _ _ => true
      | KBlob (SA kb _) _ _ => is_lit0 kb
      | _ => false
      end
  end.

Definition kx_cand0 (g : Z) (K : kentry) : bool :=
  match lit0_extent K with
  | Some (s, e) => if ext_fits s e then ext_has s e g else true
  | None => kx_wide0 K
  end.

Definition kx_candf (K : kentry) : bool :=
  match K with
  | KWord (SA kb _) _ _ | KBlob (SA kb _) _ _ => negb (is_lit0 kb)
  | KZero _ _ | KFill _ _ _ => true
  | _ => false
  end.

Definition kx_gkey (g : Z) : positive := match g with Z0 => xH | Zpos p => xO p | Zneg p => xI p end.
Record kix : Type := KX {
  kx_kn : list kentry;
  kx_w0 : list (positive * kentry);
  kx_gran : ptree (list (positive * kentry));
  kx_wf : list kentry
}.
Definition kx_bucket (t : ptree (list (positive * kentry))) (g : Z) : list (positive * kentry) :=
  match pt_get t (kx_gkey g) with Some b => b | None => [] end.
Definition kx_add (g : Z) (x : positive * kentry) (t : ptree (list (positive * kentry))) : ptree (list (positive * kentry)) :=
  pt_set (kx_gkey g) (x :: kx_bucket t g) t.
Fixpoint kx_build (kn : list kentry) (i : positive) : list (positive * kentry) * ptree (list (positive * kentry)) * list kentry :=
  match kn with
  | [] => ([], PTLeaf, [])
  | K :: rest =>
      let '(w0, gr, wf) := kx_build rest (Pos.succ i) in
      let wf' := if kx_candf K then K :: wf else wf in
      match lit0_extent K with
      | Some (s, e) =>
          if ext_fits s e then
            let g1 := gran s in let g2 := gran (e - 1) in
            let gr1 := kx_add g1 (i, K) gr in
            (w0, (if Z.eqb g1 g2 then gr1 else kx_add g2 (i, K) gr1), wf')
          else ((i, K) :: w0, gr, wf')
      | None => if kx_wide0 K then ((i, K) :: w0, gr, wf') else (w0, gr, wf')
      end
  end.
Definition mk_kix (kn : list kentry) : kix :=
  let r := kx_build kn xH in KX kn (fst (fst r)) (snd (fst r)) (snd r).

Fixpoint kx_merge (l1 : list (positive * kentry)) : list (positive * kentry) -> list kentry :=
  match l1 with
  | [] => fun l2 => List.map snd l2
  | (p1, K1) :: r1 =>
      fix go (l2 : list (positive * kentry)) : list kentry :=
        match l2 with
        | [] => K1 :: List.map snd r1
        | (p2, K2) :: r2 => if Pos.ltb p1 p2 then K1 :: kx_merge r1 l2 else K2 :: go r2
        end
  end.
Definition kx_select (kx : kix) (rb : expr) (rk : Z) : list kentry :=
  if is_lit0 rb then kx_merge (kx_bucket (kx_gran kx) (gran rk)) (kx_w0 kx)
  else kx_wf kx.

Definition know_lookupA0I (bc : bctx) (kx : kix) (segs : list Segment) (rb : expr) (rk : Z)
           (n : nat) (sx : bool) (hints : list bool) (acc : list sidecond) : lres :=
  match hints, n with
  | [], S _ => know_lookupA0B bc segs (kx_select kx rb rk) rb rk n sx [] acc
  | _, _ => know_lookupA0B bc segs (kx_kn kx) rb rk n sx hints acc
  end.

Lemma gran_div : forall a, gran a = a / 4096.
Proof. intros a. unfold gran. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma gran_mono : forall a b, a <= b -> gran a <= gran b.
Proof. intros a b H. rewrite !gran_div. apply Z.div_le_mono; lia. Qed.
Lemma gran_between : forall s e x,
  s <= x -> x < e -> ext_fits s e = true -> ext_has s e (gran x) = true.
Proof.
  intros s e x Hs He Hf. unfold ext_fits, ext_has in *.
  destruct (Z.ltb s e); [|discriminate]. apply Z.leb_le in Hf.
  pose proof (gran_mono s x Hs) as A. pose proof (gran_mono x (e - 1) ltac:(lia)) as B.
  destruct (Z.eqb_spec (gran x) (gran s)); [reflexivity|].
  destruct (Z.eqb_spec (gran x) (gran (e - 1))); [reflexivity|]. exfalso. lia.
Qed.
Lemma kx_aluop_eqb_refl : forall a, aluop_eqb a a = true. Proof. intros []; reflexivity. Qed.
Lemma kx_mulop_eqb_refl : forall a, mulop_eqb a a = true. Proof. intros []; reflexivity. Qed.
Lemma kx_expr_eqb_refl : forall x, expr_eqb x x = true.
Proof.
  induction x; cbn -[Z.eqb Nat.eqb]; rewrite ?kx_aluop_eqb_refl, ?kx_mulop_eqb_refl, ?IHx, ?IHx1, ?IHx2, ?Z.eqb_refl, ?Nat.eqb_refl, ?Bool.eqb_reflx; reflexivity.
Qed.

Lemma rel_lit_same : forall rb rk rn kk kl,
  rel_lit rb rk rn rb kk kl =
    if (Z.leb kk rk && Z.leb (rk + rn) (kk + kl))%bool then RInside (rk - kk)
    else if (Z.leb (rk + rn) kk || Z.leb (kk + kl) rk)%bool then RDisjoint else RPartial.
Proof. intros. unfold rel_lit. rewrite kx_expr_eqb_refl. reflexivity. Qed.

Lemma rel_lit_other : forall rb rk rn kb kk kl,
  expr_eqb rb kb = false -> rel_lit rb rk rn kb kk kl = RUnknown.
Proof. intros rb rk rn kb kk kl H. unfold rel_lit. rewrite H. reflexivity. Qed.

Lemma is_lit0_eqb : forall rb kb, is_lit0 kb = true -> expr_eqb rb kb = is_lit0 rb.
Proof.
  intros rb kb H. destruct kb as [z| | | | | | |]; try discriminate. cbn in H.
  destruct z; try discriminate.
  destruct rb as [z'| | | | | | |]; cbn; try reflexivity; destruct z'; reflexivity.
Qed.
Lemma expr_eqb_lit0_l : forall kb, expr_eqb (ELit 0) kb = is_lit0 kb.
Proof. intros kb. destruct kb as [z| | | | | | |]; cbn; try reflexivity; destruct z; reflexivity. Qed.
Lemma is_lit0_true : forall e, is_lit0 e = true -> e = ELit 0.
Proof. intros e H. destruct e as [z| | | | | | |]; try discriminate. cbn in H. destruct z; try discriminate. reflexivity. Qed.

Lemma know_lookupA0B_skip0 : forall bc segs K rest rk n sx acc,
  kx_cand0 (gran rk) K = false ->
  know_lookupA0B bc segs (K :: rest) (ELit 0) rk (S n) sx [] acc = know_lookupA0B bc segs rest (ELit 0) rk (S n) sx [] acc.
Proof.
  intros bc segs K rest rk n sx acc HC.
  cbn [know_lookupA0B].
  unfold kx_cand0, kx_wide0 in HC.
  destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|a wn|a1 n1 a2 n2|[kb kk] len c|[kb kk] len];
    cbn [lit0_extent] in HC; rewrite ?zmod64_eq in HC; try reflexivity.
  -
    destruct (is_lit0 kb) eqn:L.
    + apply is_lit0_true in L. subst kb. cbn [lit0_extent] in HC.
      rewrite rel_lit_same.
      destruct (Z.leb kk rk && Z.leb (rk + Z.of_nat (S n)) (kk + Z.of_nat w))%bool eqn:E.
      * exfalso. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
        destruct (ext_fits kk (kk + Z.of_nat w)) eqn:F; [|discriminate].
        rewrite (gran_between kk (kk + Z.of_nat w) rk) in HC; [discriminate|lia|lia|exact F].
      * destruct (Z.leb (rk + Z.of_nat (S n)) kk || Z.leb (kk + Z.of_nat w) rk)%bool; reflexivity.
    + destruct kb as [z| | | | | | |]; try (rewrite rel_lit_other by reflexivity; reflexivity).
      cbn in L. destruct z; try discriminate; rewrite rel_lit_other by reflexivity; reflexivity.
  -
    destruct (is_lit0 kb) eqn:L.
    + apply is_lit0_true in L. subst kb. destruct len as [l0| | | | | | |]; cbn [lit0_extent] in HC; rewrite ?zmod64_eq in HC; try discriminate.
      rewrite rel_lit_same.
      destruct (Z.leb kk rk && Z.leb (rk + Z.of_nat (S n)) (kk + l0 mod 2 ^ 64))%bool eqn:E.
      * exfalso. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
        destruct (ext_fits kk (kk + l0 mod 2 ^ 64)) eqn:F; [|discriminate].
        rewrite (gran_between kk (kk + l0 mod 2 ^ 64) rk) in HC; [discriminate|lia|lia|exact F].
      * destruct (Z.leb (rk + Z.of_nat (S n)) kk || Z.leb (kk + l0 mod 2 ^ 64) rk)%bool; reflexivity.
    + destruct kb as [z| | | | | | |]; cbn [lit0_extent] in HC; try (destruct len; discriminate).
      cbn in L. destruct z; try discriminate; destruct len; discriminate.
  -
    destruct (is_lit0 kb) eqn:L.
    + apply is_lit0_true in L. subst kb. destruct len as [l0| | | | | | |]; cbn [lit0_extent is_lit0] in HC; rewrite ?zmod64_eq in HC; try discriminate.
      rewrite kx_expr_eqb_refl.
      destruct (ext_fits kk (kk + l0 mod 2 ^ 64)) eqn:F; [|discriminate].
      destruct (Z.leb_spec kk rk) as [H1|H1]; [|reflexivity].
      destruct (Z.leb_spec (rk + Z.of_nat (S n)) (kk + (l0 mod 2 ^ 64))) as [H2|H2].
      * exfalso. rewrite (gran_between kk (kk + l0 mod 2 ^ 64) rk) in HC; [discriminate|lia|lia|exact F].
      * destruct (Z.leb_spec (kk + (l0 mod 2 ^ 64)) rk) as [H3|H3]; [reflexivity|].
        exfalso. rewrite (gran_between kk (kk + l0 mod 2 ^ 64) rk) in HC; [discriminate|lia|lia|exact F].
    + rewrite expr_eqb_lit0_l, L. reflexivity.
  -
    destruct (ext_fits lo hi) eqn:F; [|discriminate].
    destruct (Z.leb lo rk && Z.leb (rk + Z.of_nat (S n)) hi)%bool eqn:E; [|reflexivity].
    exfalso. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
    rewrite (gran_between lo hi rk) in HC; [discriminate|lia|lia|exact F].
  -
    destruct (is_lit0 kb) eqn:L.
    + apply is_lit0_true in L. subst kb. destruct len as [l0| | | | | | |]; cbn [lit0_extent] in HC; rewrite ?zmod64_eq in HC; try discriminate.
      cbv zeta. rewrite rel_lit_same.
      destruct (Z.leb kk rk && Z.leb (rk + Z.of_nat (S n)) (kk + l0 mod 2 ^ 64))%bool eqn:E.
      * exfalso. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
        destruct (ext_fits kk (kk + l0 mod 2 ^ 64)) eqn:F; [|discriminate].
        rewrite (gran_between kk (kk + l0 mod 2 ^ 64) rk) in HC; [discriminate|lia|lia|exact F].
      * destruct (Z.leb (rk + Z.of_nat (S n)) kk || Z.leb (kk + l0 mod 2 ^ 64) rk)%bool; reflexivity.
    + destruct kb as [z| | | | | | |]; cbn [lit0_extent] in HC; try (destruct len; discriminate).
      cbn in L. destruct z; try discriminate; destruct len; discriminate.
Qed.

Lemma know_lookupA0B_skipf : forall bc segs K rest rb rk n sx acc,
  is_lit0 rb = false -> kx_candf K = false ->
  know_lookupA0B bc segs (K :: rest) rb rk n sx [] acc = know_lookupA0B bc segs rest rb rk n sx [] acc.
Proof.
  intros bc segs K rest rb rk n sx acc Hrb HC.
  cbn [know_lookupA0B]. unfold kx_candf in HC.
  destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|a wn|a1 n1 a2 n2|[kb kk] len c|[kb kk] len];
    try reflexivity; try discriminate.
  -   destruct (is_lit0 kb) eqn:L; [|discriminate].
    rewrite rel_lit_other; [reflexivity|]. rewrite (is_lit0_eqb rb kb L). exact Hrb.
  -   destruct (is_lit0 kb) eqn:L; [|discriminate].
    rewrite (is_lit0_eqb rb kb L), Hrb. reflexivity.
  -   destruct rb as [z| | | | | | |]; try reflexivity. cbn in Hrb. destruct z; try reflexivity. discriminate.
Qed.

Lemma know_lookupA0B_filter0 : forall bc segs l rk n sx acc,
  know_lookupA0B bc segs (List.filter (kx_cand0 (gran rk)) l) (ELit 0) rk (S n) sx [] acc
  = know_lookupA0B bc segs l (ELit 0) rk (S n) sx [] acc.
Proof.
  intros bc segs l rk n sx. induction l as [|K rest IH]; intros acc; [reflexivity|].
  cbn [List.filter]. destruct (kx_cand0 (gran rk) K) eqn:HC.
  -
    cbn [know_lookupA0B]. rewrite !IH.
    destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|a wn|a1 n1 a2 n2|[kb kk] len c|[kb kk] len]; try reflexivity.
  - rewrite know_lookupA0B_skip0 by exact HC. apply IH.
Qed.
Lemma know_lookupA0B_filterf : forall bc segs l rb rk n sx acc,
  is_lit0 rb = false ->
  know_lookupA0B bc segs (List.filter kx_candf l) rb rk n sx [] acc = know_lookupA0B bc segs l rb rk n sx [] acc.
Proof.
  intros bc segs l rb rk n sx acc Hrb. revert acc. induction l as [|K rest IH]; intros acc; [reflexivity|].
  cbn [List.filter]. destruct (kx_candf K) eqn:HC.
  - cbn [know_lookupA0B]. rewrite !IH.
    destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|a wn|a1 n1 a2 n2|[kb kk] len c|[kb kk] len]; try reflexivity.
  - rewrite know_lookupA0B_skipf by assumption. apply IH.
Qed.

Fixpoint tagged (kn : list kentry) (i : positive) : list (positive * kentry) :=
  match kn with [] => [] | K :: rest => (i, K) :: tagged rest (Pos.succ i) end.
Definition all_gt (i : positive) (l : list (positive * kentry)) : Prop := Forall (fun t => (i < fst t)%positive) l.

Lemma filter_tagged_gt : forall P kn i j, (j < i)%positive -> all_gt j (List.filter P (tagged kn i)).
Proof.
  intros P kn. induction kn as [|K rest IH]; intros i j Hj; cbn [tagged List.filter]; [constructor|].
  destruct (P (i, K)).
  - constructor; [cbn; lia|]. apply IH. lia.
  - apply IH. lia.
Qed.

Lemma kx_merge_cons_l : forall p K r1 l2,
  all_gt p l2 -> kx_merge ((p, K) :: r1) l2 = K :: kx_merge r1 l2.
Proof.
  intros p K r1 l2 H. destruct l2 as [|[p2 K2] r2]; cbn [kx_merge].
  - destruct r1 as [|[? ?] ?]; reflexivity.
  - apply Forall_inv in H. cbn in H. destruct (Pos.ltb_spec p p2); [reflexivity|lia].
Qed.
Lemma kx_merge_cons_r : forall p K l1 r2,
  all_gt p l1 -> kx_merge l1 ((p, K) :: r2) = K :: kx_merge l1 r2.
Proof.
  intros p K l1 r2 H. destruct l1 as [|[p1 K1] r1]; cbn [kx_merge List.map snd]; [reflexivity|].
  apply Forall_inv in H. cbn in H. destruct (Pos.ltb_spec p1 p); [lia|reflexivity].
Qed.

Lemma kx_merge_filters : forall (P Q : kentry -> bool) kn i,
  (forall K, P K = true -> Q K = false) ->
  kx_merge (List.filter (fun t => P (snd t)) (tagged kn i)) (List.filter (fun t => Q (snd t)) (tagged kn i))
  = List.filter (fun K => P K || Q K) kn.
Proof.
  intros P Q kn. induction kn as [|K rest IH]; intros i HPQ; [reflexivity|].
  cbn [tagged List.filter snd].
  destruct (P K) eqn:HP.
  - rewrite (HPQ K HP). cbn [orb]. rewrite kx_merge_cons_l; [rewrite IH; [reflexivity|exact HPQ]|].
    apply filter_tagged_gt. lia.
  - destruct (Q K) eqn:HQ; cbn [orb].
    + rewrite kx_merge_cons_r; [rewrite IH; [reflexivity|exact HPQ]|]. apply filter_tagged_gt. lia.
    + apply IH. exact HPQ.
Qed.

Definition narrow_in (g : Z) (K : kentry) : bool :=
  match lit0_extent K with
  | Some (s, e) => if ext_fits s e then ext_has s e g else false
  | None => false
  end.
Lemma kx_cand0_split : forall g K, kx_cand0 g K = (narrow_in g K || kx_wide0 K).
Proof.
  intros g K. unfold kx_cand0, narrow_in, kx_wide0.
  destruct (lit0_extent K) as [[s e]|]; [|reflexivity].
  destruct (ext_fits s e); cbn [negb orb]; [rewrite Bool.orb_false_r|]; reflexivity.
Qed.
Lemma narrow_not_wide : forall g K, narrow_in g K = true -> kx_wide0 K = false.
Proof.
  intros g K. unfold narrow_in, kx_wide0. destruct (lit0_extent K) as [[s e]|]; [|discriminate].
  destruct (ext_fits s e); [reflexivity|discriminate].
Qed.

Lemma kx_gkey_inj : forall a b, kx_gkey a = kx_gkey b -> a = b.
Proof. intros [|a|a] [|b|b] H; cbn in H; congruence. Qed.
Lemma kx_bucket_add_same : forall g x t, kx_bucket (kx_add g x t) g = x :: kx_bucket t g.
Proof. intros. unfold kx_add, kx_bucket at 1. rewrite pt_gss. reflexivity. Qed.
Lemma kx_bucket_add_other : forall g g' x t, g <> g' -> kx_bucket (kx_add g' x t) g = kx_bucket t g.
Proof.
  intros g g' x t H. unfold kx_add. unfold kx_bucket at 1. rewrite pt_gso; [reflexivity|].
  intros E. apply H. apply kx_gkey_inj. exact E.
Qed.
Lemma kx_bucket_leaf : forall g, kx_bucket PTLeaf g = [].
Proof. intros. unfold kx_bucket. rewrite pt_get_leaf. reflexivity. Qed.

Lemma kx_build_spec : forall kn i w0 gr wf,
  kx_build kn i = (w0, gr, wf) ->
  w0 = List.filter (fun t => kx_wide0 (snd t)) (tagged kn i)
  /\ (forall g, kx_bucket gr g = List.filter (fun t => narrow_in g (snd t)) (tagged kn i))
  /\ wf = List.filter kx_candf kn.
Proof.
  induction kn as [|K rest IH]; intros i w0 gr wf H.
  - cbn in H. injection H as <- <- <-. split; [reflexivity|]. split; [intros g; rewrite kx_bucket_leaf; reflexivity | reflexivity].
  - cbn [kx_build] in H. destruct (kx_build rest (Pos.succ i)) as [[w0' gr'] wf'] eqn:Hb.
    destruct (IH (Pos.succ i) w0' gr' wf' Hb) as (A & B & C). clear IH.
    cbn [tagged List.filter snd].
    assert (NW : forall g, narrow_in g K = match lit0_extent K with Some (s, e) => if ext_fits s e then ext_has s e g else false | None => false end) by reflexivity.
    assert (WD : kx_wide0 K = match lit0_extent K with
                              | Some (s, e) => negb (ext_fits s e)
                              | None => match K with
                                        | KZero (SA kb _) _ | KFill (SA kb _) _ _ => true
                                        | KBlob (SA kb _) _ _ => is_lit0 kb
                                        | _ => false
                                        end
                              end) by reflexivity.
    destruct (lit0_extent K) as [[s e]|] eqn:HE.
    + destruct (ext_fits s e) eqn:HF.
      *
        match type of H with (_, ?G, _) = _ => set (gr1 := G) in H end.
        injection H as <- <- <-. rewrite WD. cbn [negb]. split; [exact A|]. split; [|rewrite C; reflexivity].
        intros g. rewrite NW.
        assert (STEP : kx_bucket gr1 g = if ext_has s e g then (i, K) :: kx_bucket gr' g else kx_bucket gr' g).
        { subst gr1. unfold ext_has. destruct (Z.eqb_spec (gran s) (gran (e - 1))) as [EQ|NE].
          - destruct (Z.eqb_spec g (gran s)) as [->|NE1].
            + rewrite kx_bucket_add_same. reflexivity.
            + rewrite kx_bucket_add_other by exact NE1. destruct (Z.eqb_spec g (gran (e - 1))); [congruence|reflexivity].
          - destruct (Z.eqb_spec g (gran s)) as [->|NE1].
            + rewrite kx_bucket_add_other by exact NE. rewrite kx_bucket_add_same. reflexivity.
            + destruct (Z.eqb_spec g (gran (e - 1))) as [->|NE2].
              * rewrite kx_bucket_add_same. rewrite kx_bucket_add_other by exact NE1. reflexivity.
              * rewrite kx_bucket_add_other by exact NE2. rewrite kx_bucket_add_other by exact NE1. reflexivity. }
        rewrite STEP, B. reflexivity.
      *
        injection H as <- <- <-. rewrite WD. cbn [negb]. split; [rewrite A; reflexivity|]. split; [|rewrite C; reflexivity].
        intros g. rewrite NW, B. reflexivity.
    + clear WD. destruct (kx_wide0 K); injection H as <- <- <-.
      * split; [rewrite A; reflexivity|]. split; [|rewrite C; reflexivity]. intros g. rewrite NW, B. reflexivity.
      * split; [exact A|]. split; [|rewrite C; reflexivity]. intros g. rewrite NW, B. reflexivity.
Qed.

Lemma kx_select_eq : forall kn rb rk,
  kx_select (mk_kix kn) rb rk = if is_lit0 rb then List.filter (kx_cand0 (gran rk)) kn else List.filter kx_candf kn.
Proof.
  intros kn rb rk. unfold kx_select, mk_kix.
  destruct (kx_build kn 1%positive) as [[w0 gr] wf] eqn:Hb. cbn [kx_gran kx_w0 kx_wf fst snd].
  destruct (kx_build_spec kn 1%positive w0 gr wf Hb) as (A & B & C).
  destruct (is_lit0 rb); [|exact C].
  rewrite B, A. rewrite (kx_merge_filters (narrow_in (gran rk)) kx_wide0 kn 1%positive (narrow_not_wide (gran rk))).
  apply filter_ext. intros K. symmetry. apply kx_cand0_split.
Qed.

Theorem know_lookupA0I_eq : forall bc kn segs rb rk n sx hints acc,
  know_lookupA0I bc (mk_kix kn) segs rb rk n sx hints acc = know_lookupA0B bc segs kn rb rk n sx hints acc.
Proof.
  intros bc kn segs rb rk n sx hints acc. unfold know_lookupA0I.
  destruct hints as [|h hs]; [|reflexivity]. destruct n as [|n]; [reflexivity|].
  rewrite kx_select_eq. destruct (is_lit0 rb) eqn:L.
  - apply is_lit0_true in L. subst rb. apply know_lookupA0B_filter0.
  - apply know_lookupA0B_filterf. exact L.
Qed.

Definition know_lookupABI (bc : bctx) (kx : kix) (segs : list Segment) (kn : list kentry) (rb : expr) (rk : Z)
         (n : nat) (sx : bool) (hints : list bool) (acc : list sidecond) : lres :=
  match know_lookupA0I bc kx segs rb rk n sx hints acc with
  | LMiss acc' hints' =>
      match know_bytes_lit segs kn rb rk n with
      | Some bs => LHit (lit_of_bytes sx n bs) acc' hints'
      | None => LMiss acc' hints'
      end
  | r => r
  end.
Lemma know_lookupABI_eq : forall bc kn segs,
  know_lookupABI bc (mk_kix kn) segs kn = know_lookupAB bc segs kn.
Proof.
  intros bc kn segs. bcfe. unfold know_lookupABI, know_lookupAB. rewrite know_lookupA0I_eq. reflexivity.
Qed.
Local Close Scope Z_scope.

Definition sym_readBI (segs : list Segment) (ss : sym_state) (bc : bctx) (kx : kix) (scr : scripts)
           (a : saddr) (n : nat) (sx' : bool)
  : option (expr * list sidecond * scripts * nat) :=
  match log_lookupB bc (s_log ss) (a_base a) (a_off a) n sx' (sc_hints scr) [] with
  | LStuck => None
  | LHit v scs hints =>
      Some (extKB bc v, flat_scB bc a n ++ scs, SCR (sc_dirs scr) (sc_reads scr) hints, s_next ss)
  | LMiss scs hints =>
      match know_lookupABI bc kx segs (s_know ss) (a_base a) (a_off a) n sx' hints scs with
      | LStuck => None
      | LHit v scs' hints' =>
          Some (extKB bc v, flat_scB bc a n ++ scs', SCR (sc_dirs scr) (sc_reads scr) hints', s_next ss)
      | LMiss scs' hints' =>

          let i := s_next ss in
          let rv := match sc_reads scr with [] => EVar i | e :: _ => e end in
          let reads' := match sc_reads scr with [] => [] | _ :: t => t end in
          Some (rv, flat_scB bc a n ++ SCReadBase a n sx' rv :: scs', SCR (sc_dirs scr) reads' hints', S i)
      end
  end.

Definition sym_stepBI (bc : bctx) (kx : kix) (segs : list Segment) (i : instr) (ss : sym_state) (scr : scripts) : stepres :=
  let g r := sr_get (s_regs ss) r in
  let p := s_pc ss in
  match i with
  | OpImm op rd rs imm => SOk (sset ss rd (mkAluKB bc op (g rs) (ELit (bv_signed imm))) (p + 4)) [] scr
  | ShiftImm op rd rs sh => SOk (sset ss rd (mkAluKB bc op (g rs) (ELit (bv_unsigned sh))) (p + 4)) [] scr
  | Op op rd rs1 rs2 => SOk (sset ss rd (mkAluKB bc op (g rs1) (g rs2)) (p + 4)) [] scr
  | OpImm32 rd rs imm => SOk (sset ss rd (mkAluwKB bc ALU_ADD (g rs) (ELit (bv_signed imm))) (p + 4)) [] scr
  | ShiftImm32 op rd rs sh => SOk (sset ss rd (mkAluw op (g rs) (ELit (bv_unsigned sh))) (p + 4)) [] scr
  | Op32 op rd rs1 rs2 => SOk (sset ss rd (mkAluwKB bc op (g rs1) (g rs2)) (p + 4)) [] scr
  | Mul op rd rs1 rs2 => SOk (sset ss rd (mkMdKB bc op (g rs1) (g rs2)) (p + 4)) [] scr
  | Mul32 op rd rs1 rs2 => SOk (sset ss rd (mkMdw op (g rs1) (g rs2)) (p + 4)) [] scr
  | Lui rd imm => SOk (sset ss rd (ELit (bv_unsigned (Z_to_bv 64 (Z.shiftl (bv_signed imm) 12)))) (p + 4)) [] scr
  | Auipc rd imm => SOk (sset ss rd (ELit (bv_unsigned (Z_to_bv 64 (Z.shiftl (bv_signed imm) 12 + p)))) (p + 4)) [] scr
  | Jal rd imm => SOk (sset ss rd (ELit (p + 4)) (bv_unsigned (Z_to_bv 64 (p + bv_signed imm)))) [] scr
  | Jalr rd rs1 imm =>
      match conc_exprB bc (g rs1) with
      | ELit z => SOk (sset ss rd (ELit (p + 4)) (Z.land (bv_wrap 64 z + bv_signed imm) (-2) mod 2^64)) [] scr
      | _ => SStop
      end
  | Branch c rs1 rs2 imm =>
      let tk := bv_unsigned (Z_to_bv 64 (p + bv_signed imm)) in
      let a := g rs1 in let b := g rs2 in
      match match decide_branchB bc c a b with
            | Some t => Some t
            | None => match decide_branchB bc c (conc_exprB bc a) (conc_exprB bc b) with
                      | Some t => Some t
                      | None => enum_branchB bc c a b
                      end
            end with
      | Some t => SOk (sjump ss (if t then tk else p + 4)) [] scr
      | None =>
          match sc_dirs scr with
          | [] => SStop
          | t :: dirs' =>
              SOk (sjump ss (if t then tk else p + 4)) [SCBr t c a b]
                  (SCR dirs' (sc_reads scr) (sc_hints scr))
          end
      end
  | Fence _ _ _ _ _ => SOk (sjump ss (p + 4)) [] scr
  | FenceI _ _ _ => SOk (sjump ss (p + 4)) [] scr
  | Load sz sx rd rs imm =>
      let n := msize_bytes sz in

      let sx' := match sz with SZ8 => false | _ => sx end in
      let a := to_saddrKB bc (g rs) (bv_signed imm) in
      match sym_readBI segs ss bc kx scr a n sx' with
      | None => SStop
      | Some (v, scs, scr', nx') =>
          SOk (SSR (p + 4) (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) v)
                   (s_log ss) (s_know ss) nx' (s_resv ss)) scs scr'
      end
  | Store sz rs1 rs2 imm =>
      let n := msize_bytes sz in
      let a := to_saddrKB bc (g rs1) (bv_signed imm) in
      match resv_inval (s_resv ss) a with
      | None => SStop
      | Some r' =>
          SOk (SSR (p + 4) (s_regs ss) (SE a n (g rs2) :: s_log ss) (s_know ss) (s_next ss) r')
              (flat_scB bc a n ++ storeok_scB bc a n) scr
      end

  | Lr wd _ _ rd rs =>
      let n := msize_bytes (amo_sz wd) in
      let e := g rs in
      if amo_alignedbB bc e wd then
        let a := to_saddrKB bc e 0 in
        match sym_readBI segs ss bc kx scr a n (amo_sx wd) with
        | None => SStop
        | Some (v, scs, scr', nx') =>
            SOk (SSR (p + 4) (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) v)
                     (s_log ss) (s_know ss) nx' (Some a)) scs scr'
        end
      else SStop
  | Sc wd _ _ rd rs1 rs2 =>
      let n := msize_bytes (amo_sz wd) in
      let e := g rs1 in
      if amo_alignedbB bc e wd then
        let a := to_saddrKB bc e 0 in
        match s_resv ss with
        | Some r =>
            if saddr_eqb r a then
              SOk (SSR (p + 4) (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) (ELit 0))
                       (SE a n (g rs2) :: s_log ss) (s_know ss) (s_next ss) None)
                  (flat_scB bc a n ++ storeok_scB bc a n) scr
            else SStop
        | None => SStop
        end
      else SStop
  | Amo op wd _ _ rd rs1 rs2 =>
      match amo_aluop op with
      | None => SStop
      | Some aop =>
          let n := msize_bytes (amo_sz wd) in
          let e := g rs1 in
          if amo_alignedbB bc e wd then
            let a := to_saddrKB bc e 0 in
            match resv_inval (s_resv ss) a with
            | None => SStop
            | Some r' =>
                match sym_readBI segs ss bc kx scr a n (amo_sx wd) with
                | None => SStop
                | Some (vold, scs, scr', nx') =>
                    SOk (SSR (p + 4) (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) vold)
                             (SE a n (amo_newvalB bc wd aop vold (g rs2)) :: s_log ss) (s_know ss) nx' r')
                        (scs ++ storeok_scB bc a n) scr'
                end
            end
          else SStop
      end
  | _ => SStop
  end.

Lemma sym_readBI_eqf : forall segs ss bc, sym_readBI segs ss bc (mk_kix (s_know ss)) = sym_readB segs ss bc.
Proof. intros. bcfe. unfold sym_readBI, sym_readB. rewrite know_lookupABI_eq. reflexivity. Qed.
Lemma sym_stepBI_eq : forall bc segs i ss scr,
  sym_stepBI bc (mk_kix (s_know ss)) segs i ss scr = sym_stepB bc segs i ss scr.
Proof. intros. unfold sym_stepBI, sym_stepB. rewrite sym_readBI_eqf. reflexivity. Qed.

Lemma coeffs_divkB_eqf : forall fk, coeffs_divkB (mkbc fk) = coeffs_divk fk.
Proof.
  intros fk. apply functional_extensionality; intros m. apply functional_extensionality; intros ts.
  induction ts as [|[k a] rest IH]; intros; bcfe; [reflexivity|].
  cbn [coeffs_divkB coeffs_divk]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite coeffs_divkB_eqf : bceq.
Lemma lin_lowbits_knB_eqf : forall fk, lin_lowbits_knB (mkbc fk) = lin_lowbits_kn fk.
Proof. intros. bcfe. unfold lin_lowbits_knB, lin_lowbits_kn. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_lowbits_knB_eqf : bceq.
Lemma lin_nowrap_lB_eqf : forall fk, lin_nowrap_lB (mkbc fk) = lin_nowrap_l fk.
Proof. intros. bcfe. unfold lin_nowrap_lB, lin_nowrap_l. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite lin_nowrap_lB_eqf : bceq.
Lemma mkSrlB_eqf : forall fk, mkSrlB (mkbc fk) = mkSrl fk.
Proof. intros. bcfe. unfold mkSrlB, mkSrl. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite mkSrlB_eqf : bceq.
Lemma lowbitsB_eqf : forall fk, lowbitsB (mkbc fk) = lowbits fk.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "#$\7p%1p%2p%3p'2g0000g000PO1g001mS10g002oS11g004JS12g004hS13Q12O1i201jpB1120S14g01JfS15g006hS16f0O1O1g01LES17f0O1Q11g01Ma!s-$0=XS18Q14Q15Q16f2O1f0O2Q17f2f0O2O3i211epB0121Q12Q10!s+$!tI%!s[,g00DiS19!t=$!se%Q!s4,2g00FfS1:!s_'g00FDS1;!sA$1O>S1<Q1<f1g00@iS1=O2S1>g01O^S1?g01P;g01PYg01Q>O1O1S1@!tl$!s$$Q18!t_23O1Q19f1!uC$3Q17f3!s6-O3ei221x!uK$2O5i231z!s3$3g01QcS1A!u]=1RBS1B!u]0B!u]/9^S1CQ11!se-i241k!wg$4!s+$1S1Dg01S]S1E!ty%D!u9-g00>TS1F!s6-?4S1Gf1g01U@S1HQ16f4O1Q1Bf2O1!ux%!vh%0?QS1IO2S1Jf0!sF&f1O2n010!s#$20000Q!t',Q!s~&V^S1Kf4!sy0JQ1E!s9+f1O3S1L!so1S1MO3i251o!v\$5Q!up'!u]%Q1K!uU%!s9/!wq-!tT1!u#+!vj%JQ!t<3Q1MO3!wm%Q!y`,!sm20!tC$Q1Bf1!u>0!s9'f0O3!s}1O2Q!vq%3!|7&X9S1N!s4$6g01Y[S1O!sE/[AS1P!sE%!z7:B!z72B!z7-!z2,61n!s3$6g01\kS1Q!vF$!}A-3!}A,3!}A%S1R!sK35!sK,5!sK'S!z|86!u4$]WS1Tf4f3!x?%U!sa%6Q!s0%2!x0$4Q17f7f4O2!s2$!uZ-Q!s1'f6!s0%!s6+0f1O1!s:1!tF&9O1f4f!tg$V!zf%Q1<g00?of!u1$S1WQ1?Q1@f3O2S1XO2O2S1Y!xF2!wk'9O1Q1Tf7f6f4O3S1Z!sU%[!xU$O!sH+Zf2!xV3S1\i271yn101122000210127!{v5!t9&8!t9%6f5f3O3S1]!t9%^!t9,!sH$]f1!t95_!t42200!vOG!v?/1_2!v?'`Q!v5'aQ1\!u77!t>8_!s%'1!tD+3!tT21f!tF$!#7-%_OS1bf0Q1<Q1>!tB$S1c!tG%dQ1\i281v!t72800Q1\!v`24!v`&;!v`%9f8f6O3S1e!sr%f!v`,!sH$ef4!v`5gQ!s%,!t'05!t'&<!t'%:f9f7O3S1h!t'%i!t',!sH$hf5!t'5jQ1ji291bi2:1ci2;3op0i2<2a0i2=2b0i2>2sxi2?2loi2@2e0i2A1in0112900081012:101263012;12<12=!s1D4012>12?12612@!s4&412A126!wsTmS1kf0Q!wh'l!y15!wc'!vj/jQ1j!u=~6!u72!#:e,1`JS1m!ys$<f0Q!#={$n!~Z&!u9$oO2Q!#:]$p!x4$!ut>`gS1q!ut-r!ut8!#972!v&A1!v&si2B2op!t0$B000:01!t^'!s-&10!#6S>Q17f8f5!#7P$s!sB59!#6V&tQ!#6-6Kf9Q!#5v$!#;J%9!#5n%S1u!{w3v!#5lFKf8Q!#5\$!sw&8!#5T%S1w!sw3x!#5WBQ!uH5tQ1aQ!tY9!su8x!s%'!|A<!vD%6!uk%yQ1dQ!#4o8v!#4o4Kf;Q!#4_$!uc&;!#4W%S1z!uc3{Q!s%,!#4Z2Kf<Q!#4J$!sn&<!#4B%S1|!sn3}Q1}!}R~6!vNFyQ1l!vC=!u_/!t{~!t{&!#3O8Q!~{6!u-$r!u-8!~a3!u<A!~at!~[AS1~!#FQ%5!#BX-2O2S20!#B[K!|Y4!#6&&Y!#>lN!sxH!#?fqQ!}K&!#:WU1!#<n~!#<n7!|''!t{~!t{N!|'U!#;fB1!u<~!u<9!#;`B!|'1DQ1Ef7O!#S51!{~OQ!#;p4[Q1Jf!#JO%!#S,1S21!#;\A^Q!#Sn$]!#Sj4S22!#;HZ!tE8!su822!s%&!|pD!sz4800Q2!#SC0fQ1Jf3!#;+$!uD43Q!s%+!sZ/iQ1Jf4!#:p$!sZ44Q24!#8p~!usIl!us<!uK/!t{~!t{&!}hU!u-7!#:m1!u<B!}h~!}hG!#[Q0!}q$!#[Q9!}z`Gf2!}y$!#\#'!#F]225!~#B!#\m%]!sh+!#FN226!~+\!tJ7!su826!s%&!~+E5!{775!#FC2!~'$!uI+!#F4227Q!s%+!#F41!~0$!s_+!#E}228Q28!~6~!u}Jl!u}<!uP/!t{~!t{&!~6V5!~6E!u<A!~6~!~6A!#eP0!}l,5!u_37f7f4f0O3S29!sB58!#b^%2:!#^/'Q1WQ1o!#M>$x!}eD0Q1Kf7Q1Tf5!#Rc%2;!#Mz,7Q2;!#fh4S2<!}|D!t|4!tq0`!tq@!t,82<!s%&!y>-2!v03s!t2'!#_d,oO2S2=!t<98!#R]%!v203Q1Kf:Q1Tf8f7f5O3S2>!v2-:Q2>f3!v25?Q!s%+1{Q1{!~8~6!v%Okf0Q!uvB!u2~!u26!u+1!wA-!#]j$!#]`&!#n4%IO2S2@!~a6!uW+q!uWA!#Qo2!ueA!~p~!~p7O!#kV&7O1O1S2AQ1N!s2$6!#eR%!s>&BQ1P!s>'5!s>&!#R=$Cf!s;14O2f3!#pa67O1!~+&Q17!~8+!#pY/C4IHe2!s6$Ci2D2!s2&Di2E4IHe1!s4$Ei2F2!s2&F!s+$BQ!#q'%!#pd$!#pE>aES2D!#pE'2EO!#pE%!s0%2!#Kf?!#?N0!#ms,2D!#ms'2F!}`&f0Q2F!#wYD!#_s$!s\+!#_s$!s_$3S2G!~A3H!#BtY!#AX32F!#>T&!t33Q!t3+!#wCB7Q2D!#7\+I!#7\0I!#wF7!yu/!yi0!yB8I!yB-I!yB2!y:%!y4%!y+%!x~/g01b`S2J!y'JcLS2K!y',L!y'+L!y',4Q!#Zg32J!#3N'!#3[/5!#>|A!#ix-!#s$$dg!#s$%2M!#s$&2N!#GA2!#v7,2K!#v7'2O!sU%P!t5$!#v7'2O!#v752Q!#@>DQ!#ES2!#ra,2K!#ra'2R!tE%S!tE,!sH$R!#ra52TQ!s%+!#Ew1!#ra,2K!#ra'2U!t'%V!t',!sH$U!#ra52WQ2Wi2G2a1n0112<!#6D7G129!s1D!#9'@!~\=K!~\,!x&&Y!u/,!sH$X!#yQ52ZQ!s%4!#7R'8!#7P'!s#&!z'\Q1tQ!yb7Kf9Q!yR%!}k&9!yJ&S2[!tx3!#qGD2!#y05Kf;Q!y=%!t0&;!y5&S2]!t03^Q!s%+!y84Kf<Q!y$%!sn&<!xx&S2_!sn3`Q2`!xu~!xu6Kf8Q!xe%!#7e+!x]$S2a!tl3bQ!s%4!x`=S2c!#^tF!y-m2P!#_%$!xu$!#[J3d!xrEd!st0S!#\t$!xa$!st4eQ!s%+!sZ/V!#\t$!xM$!sZ4fQ2f!xJ~!xJ0!}x$f0!x9%!tX4gQ!s%4!}p?c!#=LX!~Pq!xG$!#>3'!~A4h!xMEh!~A3!xL$!sy+!~24iQ!s%+!~22!xQ$!s_+!}{4jQ2j!}{~!}{4!xV$!t]+!}l4kQ!s%4!x\G!#Au/!x:-5!x:/4!z30!#K+5!#Ql-2M!#Ql&2b!wuEb!u]2!#Pd%2K!#Pd+lO!#Pd/l!#Pd6mQ!s%,^Q2^!w_~!w_3!#E<&K!#E<+n!#E<0n!#Ur6oQ!s%4!wv=!#Ek=!#LH&!#Er7n!#Er,n!#ErOQ!#EmKeDS2p!#Em+q!#Em'qO!#Kr]p!#@<+r!#Kr,r!#KrKr!#;30r!tl%s!wM3t!#Krkr!}R+!t32Q!t3+!#KrEp!y\,u!y\1u!#Kreu!x~-u!x~Q1FQ1A!s%$!x~Bf_S2v!x~$2f1O4S2w!y$+w!y$_v!y$$4f3O4S2x!y&-x!y&Lx!y&1x!y&%y!y&3z!y&lx!y&+!t32Q!t3+!y&Fv!un%f2O4S2{!y+1{!y+f{!y+-{!#X<3H3IH!s5%H!s+$!#Wy$6!s+$?!s+$>!y3'2Q!$QA95!y0$h:S2|!y-%f0O4S2}!y0%5Q!s0%!y0-6!y0J!u6$|!v>/~!y0-~!y0I7Q!s\+!vt&~!y0$3!#:L1S31!y0>6!y0P~!y0'!t33Q!t3+!y0C6Q2|!|v-32!u:-6Q32f!$PJ<6O1O1Q1N!s/$!#_&&!s;&P!s;'!yB36O1!s|&!~,%!s2%!#3H2!y/%A!s+$4!y5%f0O:!yQ%O5i2I2fk!s4$Io").
Qed.
#[export] Hint Rewrite lowbitsB_eqf : bceq.
Lemma lsplit_divB_eqf : forall fk, lsplit_divB (mkbc fk) = lsplit_div fk.
Proof.
  intros fk. apply functional_extensionality; intros m. apply functional_extensionality; intros ts.
  induction ts as [|[k a] rest IH]; intros; bcfe; [reflexivity|].
  cbn [lsplit_divB lsplit_div]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite lsplit_divB_eqf : bceq.
Lemma and_high_splitB_eqf : forall fk, and_high_splitB (mkbc fk) = and_high_split fk.
Proof. intros. bcfe. unfold and_high_splitB, and_high_split. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite and_high_splitB_eqf : bceq.
Lemma and_low_splitB_eqf : forall fk, and_low_splitB (mkbc fk) = and_low_split fk.
Proof. intros. bcfe. unfold and_low_splitB, and_low_split. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite and_low_splitB_eqf : bceq.
Lemma narrow_maskB_eqf : forall fk, narrow_maskB (mkbc fk) = narrow_mask fk.
Proof. intros. bcfe. unfold narrow_maskB, narrow_mask. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite narrow_maskB_eqf : bceq.
Lemma mkAnd0B_eqf : forall fk, mkAnd0B (mkbc fk) = mkAnd0 fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##{,p%1p%2p'2g0000S10g000PO1g001mS11g002oS12Q!s%$i201bpB1120g01iUS13g006hS14f0O1O1g01k3S15f0O1!sY$!s+%2Q13Q14f1O1f0O2Q15f!s/&2g009^S16!s1%4JS17Q17Q!tW$:<S18!s4$2O2S19O1S1:!tU$13rts!tW$1S1;i221c!s4$2i231j!s1$3i242bk!s2$4S1<g01lNS1=f2O1Q1<g00=XS1>!tn'2f1g00>TS1?!tY$1n0S1@g01`JS1Ag01_2S1Bg00@iS1Cg01O>S1Df0Q1CO2S1EO2S1Fg01O^S1Gg01P;S1Hg01PYS1Ig01Q>S1JO1O1S1Kg01nNS1LQ1FO1S1MO2S1NO2g00@LS1OQ1MQ1HQ1I!s%4!sg$!s$,S1PO!v8$QQ!u+&0?4S1RQ1Mg01U@S1SQ14f4O1f3O2S1TO2S1Uf3!sT%Q1@g00XhS1Vg01nlS1Wg020LS1Xf3!t,%YO1S1Zg021gS1[!sr&Q1Ng023JS1\!wb$:Q!sW&3S1]O!t7$^g023gS1_g00\dS1`!sO'Bg025AS1a!s`4bQ1DQ1bQ1NO2O2Q1]O4O1S1cQ18!sO$:!u$$?!s5+O2S1dQ1YQ1`!s7%g00]DQ!y;%e!sf$S1fg025^S1g!u1,Q1]O3n010!s#$2!{\%hQ10Q19!xt&27@S1ig028YS1jg00DiS1kQ1GQ1KQ1LQ1BQ1CQ1Df2!xk$O2O1S1l!s,%mg029ES1nQ14f6O1f5Q1lO3O3S1o!t3,2Q1iQ1jQ!s|84!s|-p!s,%qQ!sw%8O1f7Q1p!sw%rg02:bS1sQ14f:O1f8!sn06!zY&t!sj%uQ!w</9!w<%vf5f4O6i252p0i262l1n101121!v;%20125126i273dtsi281pi292l0!sM%7!sM&1128129i2:1xn200112:000121127121!w7-10!s4/001!zL+Q1Ag00?oS1wQ1E!{i$JO1O2S1x!vE-xO1S1yO2S1zO2Q1OQ1yQ!{n'{!sr'R!s<$!{V$|Q1kg00?QS1}O1g004hS1~!#3\$g01JfS20!|4+Q1yO3S21Q1k!#4q$!su%Yg00BcS22g02<HS23f3f2O3S24Q!sq-Y[S25!sq36!sq+!{-/!zO,z!zO$S27!zA-Q22Q23!wa$3S28!yN/!s@%7f6O3S29f7!xb&wQ1t!vO,O1S2:Q1vf4O4!x=:;1l!s@%;!s@,8129!x'0012;121i2<1v!sT%:00021012<!x43!sFC!xT-@!w|$}Q1EO!wq%w!u:$EO1!xb-2;!xD'2<Q1ZO2S2=!w3+Q!w-/2;O3!xR$1`gf0Q1Df1!|P,2>Q24!tj40Q24!~b22?!zb<101Q24Q28!s%-!wM$6f5O3S2@Q2@i2=1ki2>1ni2?2opi2@2a0i2A2b0i2B2sxi2C2loi2D1ei2E1in011!tI$81112=1012>3012?12@12A!s1D4012B12C12>12D!s4&=12E12!#:s%f!w;+Q!{~-Mg01V^S2Af4f3O2S2BO2!#8a,Q1Zg02=4S2Cf4!#6-&O2Q!#705!#6}$fg02>TS2D!sU,!vy3E!{B/!#5P%mg02@3S2Ff6!#5z'!#5w5qQ2Ff8!#5K'g02AMS2Gf:f8Q1uQ!#4o&S2H!{O8!#4T7!#4O6S2I!x`1S2J!{#9!#3j02BO2Q1kQ1}O1!~j/LES2Kf4!~e+L!#3X2Q!#3B0S]S2M!sV+!#3:6!w#%!#35$!#32/!~~19Q1=!v<$!~`'5!v7>!~[2S2N!~^7S2O!~\US2P!v^8!}|0!uh%!}w$!}_MQ!}_P@Q2@!|y~>S2RO3pB012DQ16!xJ$7!#<U&;pB1127!#Ep$!#Ek$!#Ee%2SQ2Gf2O1Q2SQ!#E[/!}i4!#C6,^!}<4!#@G-Q!#?H1r!#8l$!|3+5!|0a!#=YF!|&+|!{z4Q!#<C4!{i/Q!#;o827Q!zR9!#:,c!#8>Q!y]~!y]$Q!y]2!yW%di2F2!#LW%Fi2G1m!s1$GS2TQ2D!yV%T!yV_!#7l+f!#GC&2S2U!}%1!yz?Q!#6wNS2V!yp~!ypPf!#BY&2!yw~!yw~!yw^8!#4V,~Q17O1!#4I,DS2WQ2K!yq%W!yq^2EQ!x\xf!#H%%2S2X!xeJ!#:]DS2Y!x>~!x>}i2H1o!xC$H!xC-2i2I1!#3;$Ii2J1a!s1$JS2ZQ2F!xH%Z!xHa!#CU5f3!#CM$2!#CM8f5!#CJ$2O3Q!#C2b!#36c!#Bk'!xe~!xe~!#?U4!}}-=!}}'[Q2M!x[%[!x[R!#G12!w$_!}Q9X!}QM!wgD!t0%!#E,,f!#O{%2!#E&K!xP~!xP_H!#>H,?!#>B$!#>=&\Q2C!xK%\!xKM@Q1ZQ2U!#O3$!xS\!#IN3!#H_~!#H_U!v^,0!|0+!{z%Q2A!#f{$!s9-!v[ARQ1Mf1f3O1O2f3Q!#OyG!sV'!vO~!vOvi2K1z!vT$Kg00Ff!v4,0!v48Q2Af3f2O2S2]O2f2!yz-VQ1WQ1Xf2O1O1S2^O1S2_Q2Cf3Q1NQ!#g[-2O1O3S2`!#V_$_Q!#gN,!#c3/!sN&aQ1DQ2a!#gI&2`O4!#JM11?Q1dQ2^!#g;'Q1e!sN$Q2D!tM%2`!#WE2!#:k6Q2Ff5f4!#W=A7f6!#W=%Q2Gf9f7Q!#e;18!u-%b!#WJ$!#;;~!#;;1!#WA$]!#WA5Q2Kf3f2!#Vd0!#6@$^!#]l%2f!u+$c!#TV/!sZ4!#W@03Q1z!vz$!#cL44f3O3S2d!#WL/@Q1=!vP$2:Q2b!#WLP!#H|w!z}+2<Q2_O2!us4!#WK'c!#9G6c!yj1!~>AcQ2d!s%-8Q28!~>~>O2Q!#rf$2!#wH%X9!s1$6Q!#r1$!s=&2C0!s=&!#e3$!sT'[A!sT'n!sT/DW!sT'0!s=/F8!sT'g!s=/G[!s='s!s=/I!t&&g02Jk!s?/LP!sV'!#7F$3!sC&f1f0O3Q15f2!s1%O3ei2L2x0pB012LO5!s-$:O5i2M2fk!s4$Mo").
Qed.
#[export] Hint Rewrite mkAnd0B_eqf : bceq.
Lemma mkAndB_eqf : forall fk, mkAndB (mkbc fk) = mkAnd fk.
Proof. intros. bcfe. unfold mkAndB, mkAnd. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite mkAndB_eqf : bceq.
Lemma mkAndKB_eqf : forall fk, mkAndKB (mkbc fk) = mkAndK fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##U9p%1p'2g0000g000PO1g001mS10g002oS11Q!s%$i201bpB1120g02N9S12g006hS13f0O1O1g02OWS14f0O!sY%0!s_%Q12Q13f1O1f0O2Q14f!s/&1g009^!sK'1!t&%i211a!s1$1S15g02Q2S16f2O1Q15g00=XS17!sZ+f2f1f3f2O2S18Q18g01\kS19!sA%3f5f4O2S1:Q!s%<!sl$!tx&f5f5f3g00DiS1;g01`gS1<g01O>S1=f1g00@iS1>O2S1?Q1=f0Q!s3%@O2O1S1AO2f5f7f6O2S1Bf7f9f8O2S1CQ!s%'f8f:f9O2S1DQ1Di221ki231ni243op0i252a0i262b1i272sxi282loi291ei2:1in011200008101221012330124125126!s1D40127128123129!s4&212:123f4f6f5O2S1Ef6f8f7O2S1FQ!s%,CQ1Ci2;2b0i2<2m1!t[$;!t['<!t[pi2=2op!t0$=000:0!s#51Q1:g01b`S1G!x_$!x4&1!s-,B!s%$!x}%Q!wN-!s%'!xl09g00>TS1H!zY$1`JQ1=f5!xQ$g01O^g01P;S1Ig01PYS1Jg01Q>S1KO1O1Q1=Q1?Q1IQ1J!s%4!sH$!s$-!zm$LO2S1Mf9f3Q1;Q!y}$_2Q1>Q1LO2Q!yi'NO2f9f;f:O2S1On01!uq%!xq$Q1Of;f=f<O2S1PQ!s%'f<f>f=O2S1QQ1Qi2>3op1i2?2a1i2@2b2i2A2i0!y`-1!y`/>12?12@!s1D!x';A123Q1Df:f<f;O2S1RQ!s%,PQ1P!tG$6!tG':!tGl:!tG$!xI&!t3$4!yO4!v]&!xp-!}>%B1zi2C1x!{81B!tj%1!zo$C!zz,?!s1<!tjAEQ!|]6D1m!tD$5!v0'D!|V/?!tDe!#5M5!|e+8!v0'!s#'!sF$EQ1E!sI$1!v$5=!v$$;30!s1$512;!s<&5!s<1!tbA!#7b$Q16f4f3f2O3S1SQ1S!}a,6f6f5f4O3S1TQ!s%<!#7c0Q16f8f3Q1AO3!s2%7f6O3S1UQ16f:f9f8O3S1VQ!s%,6f;f:f9O3S1WQ1W!#6\~Q16f7f6f5O3S1XQ16f9f8f7O3S1YQ!s%,VQ1V!#6V~!#6PBTQ!#6K;U!s%$!wh'V!s%4!#6K0Q1H!s1$MQ16f<f3Q1N!w]%<f;f:O3S1Z!#4}2ZQ16f>f=f<O3S1[Q!s%,6f?f>f=O3S1\Q1\!#4j~Q1WQ16f=f<f;O3S1]Q!s%,[Q1[!#4m~!vk+!#4mB!w:+!zt+!#4c{XQ!z^9!#4^{!~H6!#4^>T!tq$X!#4^~O3pB0129g00Ff!#ER+1Q16f3f2f1O3S1^Q1^!#4n-5f4f3O3S1_Q!s%<!|@04!#3$$!#4n&!w>;0!#4MzT!~@'!s%%YQ1Y!#47~!#47B_!#47<X!s%$!w1'Y!s%4!vu08!#47/;!#47'W!#4+2WQ!~J90!#3nzVQ1Z!s%-]Q1]!#3c~!v?+!#3cB!#:&=!#3cr!z2;!#3c{!}=6!#3c>_!#4-,!#3cz2g02RLQ13f2!#SM%Si!s1$6Q!#RH%2!sC&f1f0O3Q14f2!s1%O3ei2E2x0pB012EO5!s-$CO5i2F2fk!s4$Fo").
Qed.
#[export] Hint Rewrite mkAndKB_eqf : bceq.
Lemma or_disjointB_eqf : forall fk, or_disjointB (mkbc fk) = or_disjoint fk.
Proof. intros. bcfe. unfold or_disjointB, or_disjoint. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite or_disjointB_eqf : bceq.
Lemma mkOrB_eqf : forall fk, mkOrB (mkbc fk) = mkOr fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##]kp%1p'2g0000g000PO1g001mS10g002oS11Q!s%$i201bpB1120g02UJS12g006hS13f0O1O1g02VfS14f0O!sY%0!s_%Q12Q13f1O1f0O2Q14f!s/&1g009^S15!sN%g00>TS16!t2%i211a!s1$1S17g02X?S18f2O1Q17g00=XS19!s\%4hS1:g004JS1;!s9$2Y_S1<!sS%:Q!s;$Q!s6%g00DiS1=g02[:g02\SS1>!t_$3O1S1?Q16Q11f1f3f2O2g00BcS1@g00D=S1A!s<$3S1B!sM+2f3O2Q1B!u9%f2Q1@Q1Ag02N9S1CQ13f5O1f4Q!t@$]?g01O>f0g00@iO2O1O1S1DO3Q1=!vb$3!sm&4!sm%Q!sh%6!sh%!sN/g01]WS1EQ1>f5f4O3S1FQ!s5%7f6O3S1GQ!s%,!s>$8f7O3S1HQ1Hi221ci231ni242opi252a0i262b0i272sxi282loi291ei2:1ki2;1in011210008101221012330124125126!s1D40127128123129!s4&:12;12!uo'6!uo08O!s8$!v?1!uF'9f8O3S1IQ!s%,!s>$:f9O3S1JQ1J!u#~3S1KQ!s%,!u3$7!u309O!s8$!u31HQ!tg$!s%'!u#$;f:O3S1LQ1L!u#~3S1MQ1M!t0$0!t0yn010!s#$20001!s41i2<1xi2=1yn10112<000!tL$=01!|[&0f2f1O!|P&!s2$3S1N!sC+1f2O2Q1N!w3&1!w304O1f3Q!|Y73!sN05!sN7!wL$4f3O3S1O!s5&6f5O3S1PQ!s%,GQ1G!{i~!{i'5!u#07O!s8$!u#1P!y_$!s%+IQ1I!yP~3S1QQ!s%,KQ1K!y\~!y\@!yR/!s/$!#8-3!s65!#7y%Q18f4!#7f&RQ!#7i&!s=%2!xk%S!#7o6OWS1Tf5!#7$2!#7P2Tf6!sI5FQ!#7-/HQ1H!wo~3S1U!#6F2Tf8!#6A7!#65-!#6%~!#6%$VQ!s%,!#6%0Tf9!#5|C!#5p~!#5p$WQ1W!{:~!{:L!#5f-Q18f3!#5]&XQ!#5`&!s=%1!{-%Y!#5f5Tf4!#5aBTf5!sI5OQ!#5D~!#5DCTf7!#5?~!#5?IZQ!s%,VQ1V!y'~!y'@S1[!#5B4S1\O3pB0120Q!#G[&Q11!#GV$!#GQ&]Q1T!#5O$]Q19!sH$!#5xK!#5m-!#5b4f2!#57$2!#5Z9f3!sF5!#5W~!#5W5!#5T0f5!#5Q$2!#5Q~!#5QB^Q!s%,!#5Q-f6!#5N$2!#5N~!#5NB_Q1_!#5N~!#5NX!#5C-!#584f!#CH%2!#559f2!sF5!#52~!#52Cf4!#5/$2!#5/~!#5/B`Q!s%,^Q1^!#CH~!#CHR!#5+&9g00Ff!#4a21O!s66?Q!#5w0!#<#22!#U%$!yH+0O3S1a!sF/0f!wO$a!wr&0!#9~+3f2!#<,72!#<P-!sI4EQ1>!#E5$Q1F!s%-PQ1P!z&~3Q1U!s%-ZQ1Z!xI~!xIRO2!#L4%2!#[f%]]!s1$6g02_?!s?/`b!s?%!#:Q&2!sC&!x5'4!x@'O3ei2>2x0!yH$>O5!s-$<O5i2?2fk!s4$?o").
Qed.
#[export] Hint Rewrite mkOrB_eqf : bceq.
Lemma conc_tryB_eqf : forall fk, conc_tryB (mkbc fk) = conc_try fk.
Proof.
  intros fk. apply functional_extensionality; intros e. apply functional_extensionality; intros cands.
  induction cands as [|s rest IH]; intros; bcfe; [reflexivity|].
  cbn [conc_tryB conc_try]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite conc_tryB_eqf : bceq.
Lemma concretizeB_eqf : forall fk, concretizeB (mkbc fk) = concretize fk.
Proof. intros. bcfe. unfold concretizeB, concretize. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite concretizeB_eqf : bceq.
Lemma foldKB_eqf : forall fk, foldKB (mkbc fk) = foldK fk.
Proof. intros. bcfe. unfold foldKB, foldK. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite foldKB_eqf : bceq.
Lemma lin_branchB_eqf : forall fk, lin_branchB (mkbc fk) = lin_branch fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##N^p%1p'2g0000g000PO1g001mS10g02bIS11g002oS12Q12g004hS13g00>TS14O1i201bpB1120S15i211a!s4$1g02c;S16g006hS17f0O1O1g02d]S18f0O1Q11Q10Q12Q15Q16Q17f1O1f0O2Q18f!s/&2!sI'3Q14O1!sN&2O1!sG$3Q18f2!s1'2g009^S19g00e:S1:Q1:Q14i223neg!te$2i233pos!s3$3S1;g00c^S1<f3O1Q!s5$=XS1=!t>,1!s1'f3Q14!s3'g00TjS1>f0g00\DS1?g00:<S1@!vD&JS1AO2S1Bg00\dS1C!u;$Af1g02f<S1Dg01Q>S1EO1O4g00]DQ1BO1S1FO3S1GQ1?Q1BQ!s]+2g00?QS1HO4Q!sI%IO2S1Jf0!sP4Q1DQ!s}%!sP&K!sI31Q!sn-LO2O2g00FDS1M!uX$1Q14f3g00BCS1Ng00UGS1OQ!s%-i241cn0112400060!s#-O2S1P!vG-!s1$4f0Q1IQ1LO2S1Qf0Q1LQ1IO2Q1Nn01!s_%20000Q!tQ0!t;$N!s%/!tB=Rg00>2S1S!tD$!s|1!s401S1TQ1T!tn$@Q1AQ!wn%U!xH,2fZS1VQ17f4O1f2O2!sO+!xy+0!s0$!sZ+Q!sU%7O1f4!sU:!yP-1n0g00@LS1Wf3g01O^g01P;S1Xg01PY!x'%1Q1Xg02h8S1YQ!s%0!sD$!s$+2S1ZO2Q1Wf0Q1ZO2O2S1[!zt/9g02h]S1\!wP%g00XhS1]!t`-f6!y737!yZ4^!sI38!yZ/_O2!x$'OO2S1`!t+2_!t/6!sd,a!sd,NO2S1bQ!x4E0S1cO4S1dQ1dQ1cQ!s/&d!y7-1!s$,!sw6100i252p0i262z0i272bhn2001125000121126127!sb'i281xn10112800021!sO%i291pi2:1zi2;2a!si'9!si':12;!tM+!sd1900S1eQ1e!|=0JQ!v]0Q1QQ!v0KfQ!xT'Q1]Q1fO4!v,;!#5'8Q1>Q1<f4Q1GQ1IO3S1g!s6&KQ1LO3O2Q!~:6!sI&!~=$3S1h!s6&!~@$3!~@6RQ!}[HiQ1i!|t1g02iAS1jf4!}KJjf7!}FEQ!|=2!vb1!sM-<f:Q1^Q1_O3!wi3!sA$_Q1aO3!wsLkO4S1lQ1lQ1kQ!s/&l!z}O!zk7S1m!z':5!sW+!zYLnQ1n!u]0g!un3h!udLo!vu1oO4S1p!ud9S1qO3pB0120Q19!#>:&UO1i2<1epB112<S1rQ1j!#=J$rQ!#=E;!yZ5f0f2O1!yRDf3f!st$!vlnsQ1sQ1oQ!um;Q1qO3i2=1o!ur$=g00Ff!uN72!}h53!#6^20!#7g1!}R&t!sS&G!sV6!#76+u!~H%!#<x,2Q1NQ!#>A0!#<x:!~}83!~m$uO3S1v!s6&u!ta$!#>?@2!#>?L!#3ZHwQ1w!xW1!y\$f1!#3UI6f3!#3UQ8!#3U=9!wL36!w|4a!#3r69Q1a!sa6!x/'!#42MxO4S1yQ1yQ1xQ!s/&y!#42b!|AmzQ1z!ur0t!v'3v!uaL{!wO1{!#;b:O2!#CS%3!#Ku%j\!s1$6g00Ze!s?-0k;!s?%!#4,/6!sH&!#K[%4Q18f3!s3'O3ei2>2x1!~@$>O5i2?2x0!s4$?O5!s-$8O5i2@2fk!s4$@o").
Qed.
#[export] Hint Rewrite lin_branchB_eqf : bceq.
Lemma decide_branchB_eqf : forall fk, decide_branchB (mkbc fk) = decide_branch fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##nip%1p'2g0000g000PO1g001mS10g02bIS11g002oS12Q12g004hS13g00>TS14O1i201bpB1120S15i211a!s4$1S16g02l>S17g006hS18f0O1O1g02mcS19f0O1Q11Q10Q12Q15Q17Q18f1O1f0O2Q19f!s/&2!sI'3Q14O1!sN&2O1!sG$3Q19f2!s1'2g009^S1:!t$$6i221c!t^$2S1;g02d]S1<f3O1Q1;g00=XS1=!t#,!t2+f2!s30g00FDS1>Q14g02oES1?f5!tA%O2S1@Q14!sS'g030dS1Af4f!sB$BQ!s]&32AS1Cf5O1O2S1D!sV%!s\-3`S1Ef5!s^$3S1F!s^%f0O2S1G!sT1Q!wG$:<S1Hg004JS1IQ1IO2S1J!sw,2fZS1KQ18f6O1f4O2Q1HQ!sO$!uN+0!s0$!sZ+Q!sU%9O1f6!sU8g035@S1Lf;f4f3!uv$5i232p0i242bli252bhn2001123000120124125S1Mg00>2S1N!sr$i261xn101126000210!sW$i271pi282ali292a!sr'7!sr'8129Q!sj&!se2700Q1Gf2!va'i2:1t!sJ2:00!s841n010!s#$20001!w,0Af6f5O2S1O!wT%Q1Cf7!x/%P!wY3Ef7!sT$3S1QQ!wx6!w/58!w/<!sU8;O1f8!sU:Lf=!wY,!wG9R!vV:300!w+U4!uc'!w#US1SQ!s%,!w307f6O2S1T!w3,8!w3%U!w358!sT$3S1V!w3I9O1f7!w3M<O1f9!w3<>!w3CW!w3o5!uc'!w3WXQ1Xi2;1yi2<1ni2=2opi2>2a0i2?2b0i2@2sxi2A2loi2B1ei2C1ki2D1in0112000081012;1112<3112=12>12?!s1D4112@12A12<12B!s4&C12D12<!xh23f2O2S1Y!xh,4!xh%Z!xh54!sT$3S1[!xhI5O1f3!xhM8O1f5!xh<:!xhC\!xho1!uc'!#4vc5f4O2S1]!w#,6!w#%^!w#56!sT$3S1_!w#I7!vP>!sU6:!}@>Lf<!w#C`!w#o3!uc'!|iWaQ!s%,SQ1S!|>$1!|>$1126!|>r!#@&:Q!#?e/Q1BQ!#?C2Q1F!x7Bg02iAS1bf6!#>gIbf9!#:Y$M!wTnQ1<!wU%f3O4S1c!wZWd!uZ0OQ!#=>4!#=3Dbf8!#=-Ibf;!#=%$R!u}r8!#<N%4S1e!u}WfQ!s%,!u^-TQ!#<94!#<-Dbf9!#<%Ibf<!#;|$W!v-r9!#;I%4S1g!v-WhQ1h!#:m~!#:m/YQ!#:U4!#:JDbf5!#:EIbf8!#6n$\!w+r5!#9e%4S1i!w+Wj!uU0]Q!#9S4!#9HDbf7!#9CIbf:!zU%`!u}r7!#8c%4S1k!u}WlQ!s%,fQ1f!#8f~S1mO3i2E1opB012EQ1:!#8l&JO1pB112BS1nQ1b!#RS$nQ!#RNF!#9Jff2f!s:$!x6Bf5f6O1!#9?r!#92U!#9/cf4!u@%!ugC7f8O1!#9%r!#8tWoQ!s%,!#8taf5f7!usG8f9O1!#8nr!#8aWpQ1p!#8a~!#8acf1!}i%!vqC4f5O1!#8[ri!|Ob!#8KVf3!u@%!ugC6!z%%!#8Ep!#88WqQ!s%,oQ1o!#Ix~Q1mO3!#83$g00Ff!vb,!#7_+!s33!#OR$?f4!#c2&Q1jQ!#:>8!{l~!{l+Af2f1O2!#Q:+3O!s5$!y%1Ef3!sN$3!#>jE4f2!#>jI7!#LH;Lf9!#Q&@!#?Eq4!uV&4!|qWd!s%-lQ1l!z0~<O2!#T`%3!#k}%j\!s1$6g02c;!s?-36a!s?%!#?C/7!sH&!#kc%4Q19!up%f0O4O3ei2F2x1!{8$FO5i2G2x0!s4$GO5!s-$6O5i2H2fk!s4$Ho").
Qed.
#[export] Hint Rewrite decide_branchB_eqf : bceq.
Lemma mkSltB_eqf : forall fk, mkSltB (mkbc fk) = mkSlt fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##<\p%1p'2g0000g000PO1g001mS10g02bIS11g01\kS12g002oS13Q!s%$i201bpB1120i211a!s1$1S14i222op!s5$2g038GS15g006hS16f0O1O1g039dS17f0O1Q11Q10Q12Q14Q15Q16f1O1f0O2Q17f!s/&2!sI$!tG&!tB%!sR&2O1!sK$3Q17f2!s1'3!sV-!sM$3O1!sD&4Q17f3!s3,3g009^!tT$3!s4%4hS18g00>TS19O1!t=%!uT%i231c!s1$3S1:g02mcS1;f4O1Q1:g00=XS1<!tw+f2!s-'g00BcS1=f5f4f3O3S1>Q18Q19!sD$f6!s<%!s6&0g00DiS1?g01P;g01Q>O1O1Q1?g00?QO1i242b0n0112400020000S1@Q1>i251xn101125000210!sI$!t:,4f8f6f5O3Q1@Q1=f7!s4%S1A!s\5S1BQ!s%,!sh'5f9f7f6!sh+8!s4%S1C!sh7DQ1Di262z0i271ni283op0i292a0i2:2sxi2;2loi2<1ei2=1ki2>1i!uR$00008101261012730128129124!s1D4012:12;12712<!s4&=12>127!uA,1f5f3f2!uA+4!s4%S1E!va?3f7f5f4!s\+6!s4%S1F!uw7GQ!s%,BQ1Bi2?1z!uU$1!uU$112?!uUr!z91Q!z%-Q1;!x`$4f3O4!u5$>!u&7H!sW09!yI&!sW%!y>8IQ!s%,!s`-:!yA&!s`%!y68JQ1J!x[~!x[,Q1;!wp$3f2!t^&!xS6S1K!sW08!xY&!sW%!xN8LQ!s%,IQ1I!xI~7O3i2@1opB012@g00Ff!#3q+1!s-,EQ1KQ!tg9!w+~!w++5f4f2f1!vS&=!#6j$O3!|a7H!s%-LQ1L!v[~7O2g02l>Q16f4!#9z%;>!s1$6Q!#7Z%5!sC&!#8m'5Q17!~t%!s5%O3ei2A2x2!wI$AO5i2B2x1!s4$BO5i2C2x0!s4$CO5!s-$5O5i2D2fk!s4$Do").
Qed.
#[export] Hint Rewrite mkSltB_eqf : bceq.
Lemma mkAluK0B_eqf : forall fk, mkAluK0B (mkbc fk) = mkAluK0 fk.
Proof. intros. bcfe. unfold mkAluK0B, mkAluK0. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite mkAluK0B_eqf : bceq.
Lemma mkAluKB_eqf : forall fk, mkAluKB (mkbc fk) = mkAluK fk.
Proof. intros. bcfe. unfold mkAluKB, mkAluK. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite mkAluKB_eqf : bceq.
Lemma mkMdKB_eqf : forall fk, mkMdKB (mkbc fk) = mkMdK fk.
Proof. intros. bcfe. unfold mkMdKB, mkMdK. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite mkMdKB_eqf : bceq.
Lemma zband32B_eqf : forall fk, zband32B (mkbc fk) = zband32 fk.
Proof. intros. bcfe. unfold zband32B, zband32. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite zband32B_eqf : bceq.
Lemma mkAluwK0B_eqf : forall fk, mkAluwK0B (mkbc fk) = mkAluwK0 fk.
Proof. intros. bcfe. unfold mkAluwK0B, mkAluwK0. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite mkAluwK0B_eqf : bceq.
Lemma mkAluwKB_eqf : forall fk, mkAluwKB (mkbc fk) = mkAluwK fk.
Proof. intros. bcfe. unfold mkAluwKB, mkAluwK. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite mkAluwKB_eqf : bceq.
Lemma extK0B_eqf : forall fk, extK0B (mkbc fk) = extK0 fk.
Proof. intros. bcfe. unfold extK0B, extK0. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite extK0B_eqf : bceq.
Lemma extKB_eqf : forall fk, extKB (mkbc fk) = extK fk.
Proof. intros. bcfe. unfold extKB, extK. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite extKB_eqf : bceq.
Lemma flat_scB_eqf : forall fk, flat_scB (mkbc fk) = flat_sc fk.
Proof. intros. bcfe. unfold flat_scB, flat_sc. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite flat_scB_eqf : bceq.
Lemma wr_coveredB_eqf : forall fk, wr_coveredB (mkbc fk) = wr_covered fk.
Proof.
  intros fk. apply functional_extensionality; intros kn.
  induction kn as [|K rest IH]; intros; bcfe; [reflexivity|].
  cbn [wr_coveredB wr_covered]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite wr_coveredB_eqf : bceq.
Lemma storeok_scB_eqf : forall fk, storeok_scB (mkbc fk) = storeok_sc fk.
Proof. intros. bcfe. unfold storeok_scB, storeok_sc. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite storeok_scB_eqf : bceq.
Lemma conc_exprB_eqf : forall fk, conc_exprB (mkbc fk) = conc_expr fk.
Proof. intros. bcfe. unfold conc_exprB, conc_expr. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite conc_exprB_eqf : bceq.
Lemma enum_branchB_eqf : forall fk, enum_branchB (mkbc fk) = enum_branch fk.
Proof. intros. bcfe. unfold enum_branchB, enum_branch. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite enum_branchB_eqf : bceq.
Lemma to_saddrKB_eqf : forall fk, to_saddrKB (mkbc fk) = to_saddrK fk.
Proof. intros. bcfe. unfold to_saddrKB, to_saddrK. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite to_saddrKB_eqf : bceq.
Lemma amo_alignedbB_eqf : forall fk, amo_alignedbB (mkbc fk) = amo_alignedb fk.
Proof. intros. bcfe. unfold amo_alignedbB, amo_alignedb. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite amo_alignedbB_eqf : bceq.
Lemma amo_newvalB_eqf : forall fk, amo_newvalB (mkbc fk) = amo_newval fk.
Proof. intros. bcfe. unfold amo_newvalB, amo_newval. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite amo_newvalB_eqf : bceq.
Lemma log_lookupB_eqf : forall fk, log_lookupB (mkbc fk) = log_lookup fk.
Proof.
  intros fk. apply functional_extensionality; intros log.
  induction log as [|[[kb kk] w v] rest IH]; intros; bcfe; [reflexivity|].
  cbn [log_lookupB log_lookup]. rewrite IH. autorewrite with bceq. reflexivity.
Qed.
#[export] Hint Rewrite log_lookupB_eqf : bceq.
Lemma know_lookupA0B_eqf : forall fk, know_lookupA0B (mkbc fk) = know_lookupA0 fk.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "#$`Tp%1p%2p%3p'2g0000S10g000PS11O1g001mS12Q10g03<gS13O1Q10Q!sC&2oS14g004JS15g01QcS16g00>TS17!sN$7!sV$g03=fS18O1g03?ES19i203accpB1120S1:i215hints!s8$1S1;i222sx!s5$2S1<i231n!s4$3S1=i242rk!s5$4S1>i252rb!s5$5S1?i262k!sS%6g03@`S1@g006hS1Af0O!u2$3BES1Bf0!uF&!uN$2!uQ'Q1?Q1@Q1Af1O1f0O2Q1Bf!s/&!us'3CgQ1!v'/=XS1C!s`,3O1f2f0O3Q1Bf3!s1%O3pB0126!t9$4Q1>!sR&2O1f1g00]DS1D!sv$!s]%2f1Q!s7-4!s^$5Q1=!t2/!sH'f0O4!t:&!s915!s]$6Q1<!s]&4O1f3!sJ+1f0O5Q1Bf4!s;5!tx%7Q1;!sa&5O1f4!sL+2!sN$6Q1Bf5!s=77!vr'!xu$:!sj&6O1f5!sS+3!sU&7Q1Bf6!s?9!sh'!ss%8O1Q19!ss&7O1f6!sZ+4!s\+8Q1Bf7!sA;!sl%g00FfS1E!st$Bf8f7!sT+5!sV-9O2i272x4!x'$7O5i282x!x9%8O5i292x2!s4$9O5i2:2x1!s4$:O5i2;2x0!s4$;O5i2<1x!s3$<O5!yS-Q!yN/!wc$!yN'4!s1%O3!yH3!wN$g00\DS1FQ1!w:$O3S1G!s^%!wT$G!yJ8!wD&!s[$3f2O3S1H!yQ'!wE$H!yL:!w0&!s_$4f3O3S1I!yS,!w1$I!yN<8O1f7!sc&5f4O3S1J!yU/!wB$J!yPC9O1f8!sl&6f5O3S1K!yW19f8Q!s:1!yR>:O1f9!su&7f6O3S1L!yY3:f9Q!s<3!yT+9^S1M!x%$Bf;f:f7O3!s4$C!t2$1Q19f9g0166S1NQ19f2g03DIS1OQ19g03EhS1Pf;f:g03GDS1Q!uW$1f0Q1Qf3O1O6S1Rg03GdS1Sg03I?S1Tf9g03JYS1Uf0O1f:f3O4f7f8O3S1Vf5!tV$9f8!uG$6S1WQ!s%$i2=1dn0112<00041012=0!s#$i2>1ai2?2kbi2@2kk!sL$>00012012?12@Q!u4%1!yd$9f2Q!u7$Q!u2%Q!u,&2f1g01O>f0g01O^g01P;S1Xg01PYS1Yg01Q>S1ZO!{V$XQ1Y!s%4!sB$!s$-2O2S1[O6S1\Q1Sg00DiS1]g00?QS1^O1!ul'_!uY%!yK$9g03K9S1`Q1AfAO1!v|&LXS1a!tu'f3O7Q1SQ1]Q!sm$6f7O3S1b!yB%Q19f7!vf,!~p$!{a$!zU&!u~$!sc+!yT$8g03N1S1cg03OPS1df=f<O2S1eQ1af;O1Q1d!|A$2S1ff5O4f8O!~6$S1gf7f=f<!t<$0f8O6i2A1b!wI$A0002!wh%B2hsn101121!s;%2012A12Bn01!x4%!sO$S1hi2C5delta!xZ1C!sK$1Q1h!u:%Q!v?%CO1f=f<!tt&!{K$5!v:18f9O3S1i!v:,9!u$,!v:+8!v:>Q1cQ1df?f>O2S1jQ1af=!v0%6f5O2S1kf7O4f:!v0'lf9f?f>!t2$0f:O6!v'1!u}HmQ!s%,!ue-DO1f>f=Q1af<!#82%6!ue19f:O3S1n!ue,:f8!t[&;!ue+9O6S1o!uhC@f?O2S1pQ1af>!uh%7f6O2S1qf8O4f;!uh'rf:f@!uj&0f;O6S1s!ukVtQ1ti2D3leni2E2l0i2F2n0i2G2opi2H3sx0i2I2loi2J1ei2K1ki2L1i!t:$D00081112E1112F3112G12>12A!s1D4112H12I12F12J!s4&K12L12F!#3S,1!#3S/2!}e+0dS1uf;f1O2S1v!s='0?4S1w!xp$2S1x!#4%%3!x>'wg00?oS1yf;Q1Qf:O1O2Q1yf1Q1[O2S1zO2S1{Q1Sg01h:S1|f9f3g01_2S1}!t;%f:!#67+~!s~+Q1zf;O2S20f6!}N&9f8f7O6S21g03PlS22!wA1!s41!u7+4hS23g00:<S2!#<>$5O2S25Q17g02fZS26Q1AfBO1f4O2Q!sJ'Q17f0!tW$yf>Q1Qf=!uR'4!vA$27O2i2M1pi2N1zn200112M!#7U&I12NS28g00BCS29!yO%<000210!sM$S2:Q1~!{F,8!u],!{F+!uc$;!{F0|f;f5Q1}f=f3O2f<O4S2<!{U0>f=O2S2!|l'Q1ff6O4f9O3S2>!{O$2?!|Z,f0!|T$2@!{OT!wp&23Q!vi$Q!vd%DO1f6!vd:@Q1Qf?O!v[$AQ1yf6!vg%BO2!v]9CQ!vX9DQ1SQ2<!#3+%2E!#3+,Q!~n2|f=f7Q1}f?f5O2f>O4!vK-!~q,k!~h'S2F!vB%GQ!~[W2HQ!s%+!v>8E!xE$!v>9AQ1Qf@!y|'7!v;%I!v;;J!v;:K!un&<f6Q1}f>f4O2f=O4f:!uV%L!vL,;!#81+!z2+:O6S2M!vb2>f8Q1}f@f6O2f?!vb0dfAf@O2Q1af?O1Q1qf9O4f<O3S2N!vh%Of;fA!#6W%0f<O6S2P!vxVQQ2Qi2O2k0!#5~wO!#5~$Q1W!tG-100!s74!#6H64!}x$!x=$9f!#4$'1n0S2RQ1wf2f8O2!xT&8Q1Qf7O1O2f!#B9$2SQ23!w[$5O1!#71$RGS2Tf>f8!#FH$Sg03SeS2Uf7f8f0O3f5f6O3Q22i2P2bs!xu2P00S2Vf3!#EU&f5f4O6S2W!vq1f4!#Ex+f5O6S2XQ2X!uU$N000300!yj$!s'$Q2!#F>%!s%&21Q21i2Q3lo!v/%5!wU'N1012F30!w?,!s1C40!wG$Q!wU&0!#:U-f2!u9,f3O6S2YQ2WQ2YQ2X!#:_+!#:1&!#G4&<!#:''f2!#:$$6S2Z!vf%UFS2[f:f;f4O3!#B5%2\!uG%!#9s&`!#8^&!so$a!so'f4!#@3$2[f9f:f3O3!#:U%2]!#7n,Q!#7X02[f;f<f5O3S2^Q!#7$&_Q!#6pUS2`!#D|82`!u00!#B=14f3!#B=&2^!#62&a!#62<2[f=f>!z8$!#5c&b!#5cXcQ!s%+!tn/EO1f?f>!#EX%!xI$7!vx+<f=f6O3!#4\&d!#4\,Q!#4F02[f>f?f8O3Q!#3q&eQ!#3aWfQ2f!#B[~!#B[52Yi2R1Ki2S1wi2T1vi2U2hii2V1mi2W2a1i2X2n1i2Y2a2i2Z2n2i2[1c!sr$R000:30!tH$S12T21!s1$D3!s-&12K21!t[$U2012J12V3!s-%!s9'>12F4012W12X12Y12Z!sb,[!sG'!#SA&!|x,!|p%RQ1VQ1BfAf@f=!#RG/9S2gQ!s%$!zh1!#RB%!v#-!#R1%S2h!#R4:\Q1_!sr%!#6O&3VcS2ifA!#Lb$!#PV1!#PE-!tk4!#PL,9S2j!y],gQ1BfCfBf?!#Oe/9S2k!y_FS2l!yb3m!}Y:!#Lp&2ifC!#OR7!#OA-!tc4!#OH,9S2n!u6,lQ1BfEfDfA!#Nk/9S2o!u6Hp!u63qQ!s%+!u#+D!#Nl7!#N[-Q1BfDfCf@!#Nb59S2r!u#,rQ1BfFfEfB!#N&/9S2!#3hFS2t!u#3uQ2u!}s~!}s6S2v!#MS0Q!#ME&Q!#M74{Q!#LC'20Q1BfBfAf>!#L@/9S2wQ!#L;@S2x!sk'!#D~%g02iAS2yfB!#K|$8!#D=7!#K%0!tM4!#K0,9S2z!wl+2?!x?4f0!x9%{!wlH|!#JJAyfD!#JE$!#IY8Q!#IJ0!yV-2GQ!y?J}!v`3~Q!s%+!t]5E!#Hd$!#G{8Q!#G[/!}$4!#Gb,9S30!tz,OQ1BfGfFfC!#G#/9S31!u9G3!y%2S33Q33!{Rx!#F|&2g!#F|1!s73!#:i5!#F|7Q2SQ2VQ1B!ul$;!#Ea/9S34!y63!~l%<!#Eh/9S35Q35!tA$!#Eh434!#8k%!s%&wQ2w!sQ$!#EayS36Q1B!x`$:!#Ek/9S37Q34Q37Q35!#Ek92ZQ2\!tr%!v>'ifB!#E66!#Dz1!}J-_Q!}3I38!yM39!#:2839!tZ,D!#D`6!#DT0!}</b!}<J3:!tZ3;Q!s%+!tK+E!#D=6!#D%0!|e/eQ!|NJ<!tK3=Q3=!#8z~!#8z53>Q37!s>$!#C;$!#BD$!#C;}S3?O3i2\1lpB012\Q1M!zK$5!s+$!s/+7pB112Zi2]2k2!s2$]i2^2b!s2%^!s+$Xi2_2k1!s2$_i2`2b!s2%`S3@Q2if;O1Q3@!#pu0Q!#CWL!#lK$!#CO06Q1bQ!#B433A!{$:A!sp&7!#B146Q1iQ!#@n33BQ!s%+!|s&!#@k46Q1nQ!#?P33CQ3C!yT~!yT6!#?ME!#>W+:Q1~Q!#<h:DQ2EQ!#;Z33DQ!s%+!sO&KQ2LQ!#9p4EQ3E!#9p~!#9pW36Q!#6yU!#e?$!#6v06Q2]Q!#674F!z5:F!yR7!#64$6Q2aQ!#5M4GQ!s%+!sa%9!#5J46Q2dQ!#4c4HQ3H!z5~!z57!#4`~!#4`4Q3?!$0_%A!#4[%23Q25O!#3s$JS3IQ2y!#3s$I!#3s4!#H[G!#Ge3f6f4O1!#G]>!#FBAf8f6O1!#F?>!||5JQ!s%+!ss29f7O1!#EU>!}H5KQ3K!}H~!}Hh!#;C~!#;C7!ya$i2a1o!yf$aQ!$2s%!yE$8!#Wn2P!#Lr$Qf8!$'u1Q1SQ1Tf8Q!$'c%9f3O4!$$-$!uM$!#Em'!#X/D!$':<!tJ-!#c+&Q1b!t-&!y6&if@!sN%a!sN'!$%k2!#g0$!#A`'6!#Gq3!#Kd'5O!#Cv%!#{q<<f;!#l9$:!#s?$5O4f7O!$4t'!#Qq00f7O!#E0$!#_TO3L!#6S9L!uk,!#G@/!#Xp'_!#G@9!uC7!#uV,!$$f$9!u=&!#GjG!u%3MQ!s%+!tr+!#Zd/!#Xc'!#Zd/!#ZG-!w77!$&c+!$#p$!$&Z%Q!#ZZG!tr3NQ3N!#8u~!#8u5!#6v1uf:f1O!s5+wf0f9O2!#X_2wQ1y!$3t'O2Q1zO2!#sm%8f3Q1}!sl%f9!}$'S3O!sb-zf:O2Q2gQ!#~<F!#U9/A!#}u;=Q1Qf<!t\$27!#vn8!#7?83O!#bS-!#b6-!uF$:!#}A$<f3O2f;O4S3P!xl-!$3[+!#}8$8O3S3Q!xo%k!xoT!ug6C!#|x;?Q1Qf>!ug%B!ugO1SQ3P!#pD$!{O>|f<!#|c$>f5!#ys$!{[8k!{['S3R!{^]SQ!s%+!uy5D!#|[82AQ!#|G:!un<1|f;!#|A$=f4!$&Y$!#p[$!#S&9!$#d&8!$#d$6!$#d=!#{z$;O3S3T!v#%!#p|U3UQ3U!#>O~!#;:$!tA'100!s74!#3%6!~[$7!#[c2!#{\%7!#{\'7Q1Qf6!#{\+!#{Y0Q2Tf=!$Ca$Q1SQ2Uf6f7f0O3f4f5O3Q22!wz2P00!#?`$!v@-Q34Q34!tr$!#\<57!#=o'Q35!#o%,!#\<yQ1Bf=f<f9!#\7+f2O9S3V!tY$VQ34!#z~:\Q!#yz+4!#yz&!#S^-Q!#p26!#zZ+8f9f3O3!#@]%!#4n;!#{l%5O3S3WQ!#4G\S3X!#>/9X!t},!#oy3!#zO%3W!#3sB!#y%%7O3Q!#3L^YQ!s%+!tc+!#o]3!#zD+;f<f6O3!~_C!#|9%8O3Q!~8_ZQ3Z!#=q~!#=q53V!s;$!#I,~!#I,,O2!$55%;!$Zs$2j\!s1$6!#~p%!s=&3X?!s='@!s=&!$Nk$!#ZR$!#P$$!s@,!$Ox%8!#?'$[!$Ub0Q!$OQ$Q!s>3O3e!$Uu&!$Uo&!$Ui&!$Uc&!$U]&!$UX&i2b2IH!s4$bi2c4rest!s4$c!s+$Rf0!sR&6O5i2d4segs!s6$dO5i2e2fk!s4$eo").
Qed.
#[export] Hint Rewrite know_lookupA0B_eqf : bceq.
Lemma know_lookupAB_eqf : forall fk, know_lookupAB (mkbc fk) = know_lookupA fk.
Proof. intros. bcfe. unfold know_lookupAB, know_lookupA. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite know_lookupAB_eqf : bceq.
Lemma sym_readB_eqf : forall fk segs ss, sym_readB segs ss (mkbc fk) = sym_read segs ss fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##Nap%1p'2g0000S10g000PS11O1Q10g03<gS12O1g03Ybg001mS13g03[BS14g0166S15g01QcS16g00>TS17g004hg00:<S18Q!s%$g002oS19!s{%=fS1:O1O2S1;Q14O2S1<Q16O2S1=O1S1>i203sx'pB1120S1?i211n!s4$1S1@i221a!s4$2g03\`S1Af1f0g006hS1Bf2O1O3g03^@S1Cf1f0f2O3Q14Q13Q15Q1@Q1Af2f1Q1Bf3O1f0O4Q1Cf2f1f3!s3%5!sQ$6Q1?Q1Af3f2Q1Bf4O1f1f0O5Q1Cf3f2f4!s5'6!sU$7Q1>Q1Af4f3Q1Bf5O1!sy$0O6Q1Cf4f3f5!s7,7g009^S1DQ10Q12!w5$Q!w=%9g004J!s|$7!s<$7!sD&:!wN$?ES1Ei233acc!u{$3i245hints!s5$4i252sx!s2$5!vR%i262rk!s2$6i272rb!s2$7S1Fi282k!vy%8i294seg!sm%9S1Gg03_]S1Hf6O1Q1Gg00=XS1I!u^$EQ1>g03a>S1JQ1Bf7!tk$b`S1Kf5!s2$d:S1Lf3!s2$eUS1M!w3$2f1g03foS1Nf4O1g00]DS1O!uT$O8g00FDS1PQ1=g00\dS1QQ!y2$Q1QQ!yC$!s/$9!v--hLS1RQ1Bf:O1f2O2S1Sg03ihS1TQ1:g03jES1U!sG'6f5O3f1O3O4g03kdS1Vg03mBS1W!u9&n^S1Xf7!y-$3S1YO4g040;S1Zf8O1O!zl$[!uv%f2f8g041VS1\f!wl$Lf5O1Q1M!xl$4f3f0f1O8Q!uG$Q!uBBQ!u=%<!u=']Q!u8$Q!u3%<O1f8f7!u3'Q1VQ1Wf9O1Q1Xf9!t|'^O4Q1Zf:!tw'_!tIK0!s4$9Q1Xf8O1g01RBS1`Q1Zf9O1O1f1i2:1xi2;1ei2<1ln10112:0002002012;12<S1a!u&0;O1f7f6O3g00\DS1b!wW$431S1cf7f6f5Q1aO4f1O3S1d!uM-8!ta,0Q1!u[&!s;$O!s5$f0i2=1t!tS7=!v#%e!w}$4PS1f!u;+S1g!v4%hg00>2Q!#3s$ii2>1vi2?4scs'i2@6!|Z$'n!t&'33112>12?12@21!s-%00Q1ii2A3scs!sO4A12421!s-%00!|9'44oS1jf7Q!|/%Q!|&%Q!{},Q!{x%Q!{s+S1k!x,Ig046NS1lf:f2O2!wI%g047gS1mf:!{Z%S1n!w-%oO4Q1Y!y>%!{7&!tq%Q1Hf9f8Q!{2@9S1p!yjKlf<!t^,Q1mf<!{$,S1qO4Q!zn2!t#K!y|+mf;!yw%S1rQ!yX'eO4Q!xX'sQ1i!x7E!x0BS1tO3pB012<Q1DQ10g049CO1Q1Fi2B3logpB112BS1uQ1j!#6'$uQ!#5~,f0!xcL7Q!#3c&Q1pQ1_Q1h!u9gQ!u92!#:S$!vn%!#8r$!#<>$S1vQ1m!u9%v!u9/Q!zJKQ1S!wd%f3!z7$2!#4^&!z19!ycL!#5d%f5!yZ$!s|+!yW`f4!yT$2!yQ6!w;w9Q19!w,$>Q1l!w&%!s9/!w3Vf3f2O1Q!~2?!w#Jf5!sp%!}L8s!v+q;g00Ff!ud-jf6Q1K!{n%L!tV%Mf2!#BM$Q1N!|A%!#5l&!#4+L9!#4+09f5f4!#<-1!wK$Xf6!#<-$!um%7!#5k28f7Q1\!sR%L!tt%Mf4!wD%!#5k$!tbM;!tb/r!tZ08O!#;,&!tZ,9!{>Q!#=\,7O1Q!#=W$8!#=W$!#=H9w!t['nQ1b!s/$cf6f5f4Q1w!#=1$!tq-7O!#=-57O!#=-,!#=%;O4Q!#<y$!t]$!|qkO2!#Al%6O1O1g04:`!s1$6!#?h%!s='<@!s='J!s=/=c!s=%g04?I!s?/@m!sV'!}L%A!v0%!sG$!xe$1f0O7Q1Cf5f4f6!s9,O3ei2C2x2!{P$CO5i2D2x1!s4$DO5i2E2x0!s4$EO5!s-$:O5i2F2ss!s4$F!s+$9i2G2fk!s2$Go").
Qed.
#[export] Hint Rewrite sym_readB_eqf : bceq.
Lemma know_lookupB_eqf : forall fk segs, know_lookupB segs (mkbc fk) = know_lookup segs fk.
Proof. intros. bcfe. unfold know_lookupB, know_lookup. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite know_lookupB_eqf : bceq.

Lemma sym_stepB_eq : forall segs i ss scr,
  sym_stepB (mkbc (facts_of (s_know ss))) segs i ss scr = sym_step segs i ss scr.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "#%wRp%1p%2p%3p%4p'2g0000S10g03<gO1g04BUS11g03Ybg03[BS12g009^S13Q12g0166S14g01QcS15g00>TS16g004hS17g00:<S18Q!s%$g002oS19Q!t-$=fS1:O1O2S1;Q12O2S1<Q15O2S1=O1i203sx'pB1120i211n!s1$1i221a!s1$2i233scr!s3$3S1>g03^@S1?f3f1g00<;S1@g041VS1Af1O1O1S1BO3Q1>g00=XS1Cg04CAS1DQ11Q1Df3g04D_S1Eg04F=S1Ff4!sp$DiS1Gg04GVS1Hg04H@S1Ig01PYS1JQ!s%1g01Q>S1K!t=%LO!tF$O1S1MO1S1Ng04H^S1OQ!s1$IDg04IdS1PQ1I!sf'2h8S1Q!s4$!sl&RO1S1SO1O1f0O2g01P;S1T!tA'Q!sN+UO1S1V!vq%WO2O2O1S1Xg00?oS1Yg04JLS1Zf4O1Q1TQ1LO1S1[O2S1\O4g00]DS1]Q1:O1f3O3S1^Q1EQ!u{%Q1GQ1HQ1NQ!u1$Q1YQ1WQ!sr%!t7$2O1Q1\O4Q!sh0_!sh2\O1!sm4!t^&!ux%QQ!u^,S1`!t%&!s|2aQ19Q1Dg04KeS1bg006hS1cQ1@Q1Af5!v&%dO1S1eg04MFS1fg04NaS1gf5O1f!v>$hO2!tk&6f3!tk$!tZ$6O1Q!v2%iO1g01O>g01`gQ!v]$P<Q1Nf0O2!t}'VO1S1j!sw%kO2g02f<!x#,!wq$O^Q!wq&!s:$!s3$M!vS%S1l!uQ-5O3S1mg04PbS1nQ!s%4i241xi251zi262opi271bi282sxi292loi2:1ei2;1ki2<2i0n011240008111251012130126122127!s1D4012812912112:!s4&;12<121S1oQ17Q16Q1D!s/'7Q16O1g02l>S1pQ!wW+6!wW%qO1S1rf3Q1fQ1gf6O1f!uz$s!s7-!vg$tO4S1ug00FDS1vQ16!x{%w!t61Q1pQ!su%bQ1rQ1sO2!s1'tO2O4S1xQ1wg04R@S1y!sQ&sQ1tO4i2=1tn1!v='21012=00!s841Q!~h$ScS1zf7Q!#5+$JS1{f0!{+67!{+0U!uk%|!uI%}!{/%!sP/!yz$~!wj$=0002000!yo$!x|&6O3S20Q10!w&%g03mBS21f5O1!x}$EQ1zf8!sC${f!|c78!t]&|!w+$22!tP08!tP'23!tP3g00\DS24Q1:g04U=S25f1f5!wk&8O1f4O2!s4-3!}V/O3g03kdS26f0g03n^S27f7O1g03foS28f7O1O3O3i2>5dirs'!w:-002112=12>S29!wR/!tn$1S2:!xi$=Q1Df5f6g04V\S2;!y~,7!w9$2<O1S2=!tp&7!yk&2>!v'$j!ya$2?O3S2@g04X=S2Af4O1g04Y]Q16f4f3f3f3g00BCi2?2sz!v?$?00040!s#&S2BO4Q18Q1<Q15Q1Df0!s4$;Q12Q1Df1!s4$9!x'$:O1!s9&Eg04ZIS2C!wJ&>!wJ+D!x5$0Q19!tW$[iS2E!y^$RO1S2Ff9g04\VQ2Fg00?QS2Gg04]9O3S2HO3S2IQ1gf>!sa$]US2J!s5,_0S2Kf9!uz$3n01!u5%!xW$g03b`S2L!tU%Af>O1f4g04`IS2Mf>O1O6f0f2O3i2@2p2i2A1vi2B3scsn200112@000!~y$A12Bi2C2p1i2D4scr'!sH&C!sH'@12Di2E2p0i2F3nx!sG'E!sG'C12FS2NQ1n!xg2E00!xd$7Q14!vh$g04adS2OQ2Mf6O1Q2;!~\%Q2?O3!#7y$2CQ1~!xk&Q24g049CS2Pg04cCS2QQ2;Q!y603O2S2RQ1kO3S2SQ!y#%!sF-!|N$TO3Q2L!z~%!z'&g040;S2U!sK$0O6g03ihS2V!|H$3jES2WQ2=Q!sy+O3g04d`S2X!s=2O3f6O3Q1ni2G2r'!uy2G00S2Y!#:J'2g04fBS2Z!#5%%tQ1GQ2?O1S2[O4Q1i!#9I12\!sa,Q!s\11H!y|$U!#<]$O1S2]!sh8^!sh:!#7]'!|c$_!sb8`!sb&5!u/$g`S2aQ1eg00D=S2bQ1hQ!u,%!{y$5!{y+c!sn-4O3S2d!uw0i?S2e!u>/2F!u9'fO3!tU6g!u9/a!u9+!u':h!#6^%7Q1~!#7:2i!sB&5Q2c!sB-!ts$j!#=C&!ty-jZS2k!t?Cl!sY0l7S2m!sV+!uE7n!#8d&4mQS2o!{61!wT$p!t`%q!#62/!{a&2pQ2GO3S2rQ2Ag04o5S2s!zI$1S2tg050PS2u!s7$!#5=UQ2CQ!#5%/Q2EQ2Ff8Q!#4]$v!#4N%Q!#4X'Q2Kf8!#4S6S2wQ!#4Q1Q1vQ14Q!#8F->!u/%x!}k+>O1f7O2S2y!u^$O2!#4z&!#4h6!#4Z6!#4M8z!#4M9n!u'-10!#=G%Q2o!tp,8!tp%{!tp+8!#:5&|f5O3!#55$!s[$M!#=1$!xK%51kS2}f0!ud09!sr%~O1S30!su&9!#4T%31!xG%32!#5`+!|g$9!|g'33!w_53!w_%34!sq&!w_&!s0$Kf3O1Q1GQ2GO!we535Q24Q2PQ2QQ32Q2AQ2s!#Cu%36!tj-1O2S37!#6@$9!#6@&!t-$Uf9O1g00>2S38Q14O1O6Q2VQ1:Q2WQ30Q32Q36O3Q2X!s4-O3f8O3!w@6ni2H1r!wk2H00S39!sT4S3!#?7$7g01\kS3;!#9V%53IS3<!#J#$!x84:!uS%=O1S3>!uX&:!wD'?f6O3S3@!#:P0Q!#:K$:!#:K$3>Q3?!zU&S3A!}U,9f:!xV0;!t8%B!yJ+;!#:I%3C!xS&D!w7&!#A-$3EQ2u!s2$!}jZ!y@%B!y@+F!y@5;!y@&GQ1g!sP$!y@%!s0$K!to$!y:6H!y:,!uV/B!u+%IO1S3J!uY&BO1f:O2S3K!uY&L!uY&!~A%3Mg054gS3NQ3Jf>f8f1!s_-9O2S3OO5!y}%B!y}'BO1f4f7!ym'f0!ya$JQ3LQ3MO3O3S3P!#@v$I4vold!#3&2I!#3&M!#3#;!#=h3!zz9J3aop!sS2J!sB$!s%Gi2K1ii2L2rdi2M3immi2N3rs1i2O1ci2P3rs2i2Q2rsi2R2shi2S2fmi2T4predi2U4succi2V2wdi2W2aqi2X2rli2Y3csri2Z4u!s|$[3fmti2\3rs3i2]2rmi2^3dsti2_3srci2`3dirn0112K000S2112L12M!s-33!s-%N12M4112O!s1$P12M5112?128!sE$Q!sE&?!sE+4!#Q\$!sB'!s4/R!s4,N12P30!sMH5012S12T12U!s:%!s^&N12M0000!sT1!sb2112V12W12X!t+%6!s72N12P71!sY$!s=3!sp0Y!s4,Z!s4&[!tT+!s4&!uw&7!sP%!sE+P12\12]6!s=5]!sm0]5!sH3!s7I^12_!sj+4012`!sH+3!t-,!#_,&Q1^Q1_Q!#ZG+56IS3QQ1dQ1hO2S3RQ1m!{&8!#WZ~S3S!#WZ<mcS3TQ1q!#U|+Q!#Vp3!sG'3QQ1qQ1sO2S3U!s4'tO2S3V!s]$g057gS3W!su0S3X!#VqG20Q!#R]6!#8w'Q1?f9f7Q2<f6g059GS3YQ2<Q2>Q2?O3!#L,&2BO7Q!#Mh9S3Z!#:A7!uZ$Y!uR%!#Mf%S3[!#Mi5!#>1&!tG%!#MQ%3\!tJ+!#MC5Q!#M>+S3]!#72$g047gS3^Q2<Q!sd+O3g05:eS3_!s=2S3`!#M?'!#M953a!#Gj-5<DS3b!wG&tQ!#M183c!#J4,!sT/!#Lu73d!sT:!#II73e!#Lg-5=_S3fQ1dQ!#Lb,!#LS33gQ!#Ko/3f!t3ChQ2iQ!#K=65?;S3i!seCjQ!#Jh+5@US3k!x?$!#JZ$3l!z28!xd'!#Jb$Q2tQ!#JI%7!#JI[!#I\;3YQ2xQ!#I=o!#I:HS3m!#3-%3kQ2{Q!#Hv$S3n!#Hy8Q2}f0!t|$~Q!#HR'oO2S3p!u\&33Q!#GS/oQ36Q!#G9=Q!#G4'S3q!#G7%3^!t-$o!#G7$3_!s4-S3r!#G:<!#G54!uf6s!~p&!#G,%Q!#G$/3kQ3=Q!#F^&t!#F^;3Y!sN%!#F^'u!yY0=f;Q3Bf:!sN$BQ!#FG%Q!#F8+7S3v!y\Y3FQ!#E?-3YQ3IQ!#Du'wQ3Mg05B6S3xQ3I!#Di%3OO5S3y!#D^:S3z!#Da'3_!sv$w!#Da%!zC7!#DV~!#DV0!#DO4S3{!#DF=!#<N3!#Bq~!#Bq~!#Bq~!#Bq~!#Bq~!#BqBS3|O3i2a1opB012aQ13g05CUS3}!~M,9!s%%pB112_i2b3old!s3$b!s+$J!s+$VS3~Q3xQ1BO1Q3~Q1CQ!#|#+!#Cx,oQ!#kp,!#90/2@!#@+G40Q2YQ2\Q2^Q2`Q2dQ2gQ2!#;102l!#:Y'Q!#]{,!t=1r!#:</!#Z^9S41!|s5!#Uq&!#5e9!#U82!#Tv,!#5>0D!#53/42!#53hLQ3Mf@!#4t+4!#RQ;!#R9$!#4Y~!#4YR!#4V~!#4V~!#4V~!#4V~!#4V~!#4VnQ3|O3pB012:Q13Q19Q3}Q16!#4$$!s+$:S43Q3k!#4-$43!#4-@!#3JQf5!#Ft$2Q!~l7!sI%6!#D4$2Q!#b&5!#34=f8!#Ao$2!#3:=!~woQ!#@`<!~m~!~m~!~m~!~m~!~m~!~m~!~m~!~m[7!~m&1{Q14!~g$M!~m'4Q3Y!~m&4!#?uTf5!#Y&%2!#?|FQ1!#Y#8f4!#X{%2!$#c7!}P%f5!#Xt%2S45!#XtI!#ol+2=Q!s\+!#op$!s81!#Xd=!#A|M!#UE9f5!#UA%2!#UA~4f<!#U=%2!#U=~!#U=2!uq'!#U,>f7!#U%%2S46!xR+!#T~146!#T~K!#u4/!s^$!#u4'!s4&!#Tx_!#F6?!#Th;f8!#Td%2!#:F%!#FI2f9!#T]%2!#FP-!#:Tff@!#TV%2S47!#:^A!#qx0!sU$!#T=~!#T=Z!#:s~!#:s~!#:s~!#:s~!#:s~!#:ssi2c1spB012cQ13g02bI!#T/&!#m}$pB1127!$QX$!s+$OS48Q3W!#;0%8!#;0=1!#oD7Q1u!#o241xQ1wf4!#n^'3S4!#n4/!#n^S!#mj3!#mP$!#lZ&!#:g%!#l>-4:!#:j%!s;-!#lP>4;!#:mG!#f9+!#7}:!#el$!#e-'!$,?%!#dx%4<!$,B&o!#74dS4=!#77O!#d_-!#d9W!#c:,!$$u%!#c:~!#c:_4>!#5~~!#5~~!#5~~!#5~~!#5~~!#5~s!#c5'!#bz,:Q3Q!#5]$!s:/!#5f:9!s7&hO1!$#U~!$#U:!#74O!$W2$f4Q1s!#G;$t!$7/$wQ!#~uG0!#7=>!#66L4=Q!}L~!}L~!}L~!}L~!}L~!}L~!#`0&4Q15!#9v&!$jy$!#@B$S4?Q3_!#@<%?!}T;!$0Z;!|-?Q3UQ!$02%Q!$/u`S4@!#@@C4:f5!#@&,2S4A!#Sqb!#@&S4<f7!#?p%2S4B!#P%~!#P%0!#?pmf@!#?l%2!#Ni~!#Ni~!#Ni~!#Ni~!#Ni~!#Ni~!#Ni~!#NiOd1lpB012dQ13Q4?Q3^!#5-E!#3aFAQ!$:+?!#3SyBQ!$2FaQ!$,?~!$,?~!$,?~!$,?~!$,?~!$,?p!#>]+!|;$3;!$,,0!#Ww%S4C!s/$6S4DQ3f!|\&D!|\D3a!{y,!$AN'f3!$AE+3!$AE3!$AB/!#X8$!$d>:4E!|m93s!{W~!{W~!{W~!{W~!{W~!{W~!#G6%g01b`Q!{D,FQ3i!{D&F!{DP!$I;$!$Hh14E!zP~!zP~!zP~!zP~!zP~!zP~!zP3Q4DQ3b!#6`N!#6+4[!#6+5!sM6]!sM74E!{29!$PD$!{2~!{2~!{2~!{2~!{2~!{2~!{218Q3T!#ohB!#VR<49!#VR3!z{$!#VN$3!#_Nh3aQ3cQ3dQ3e!{`~!{`~!{`~!{`~!{`~!{`~!{`Gag00Ff!{Q,!%D_&3f1Q1X!$vo%3O!$vo%4G!#7#,2!#7N'!sS$!%Gc93!%Gc,!seA4GO!%={6!tK$!%GL4!se$9Q1DQ3Q!$wU%!%+L$4H!$vo%4!$}l%4I!%G,'5f3Q1GQ2cO1Q!%Eo/4O3!|$=4!#l'~!#l'43TQ1df!%Dr&5!$}P%4JQ1hO!$l`9d!$l`%dQ4JO2Q3R!#cF%W!sA%!sb&!#cSG1EQ1zf6!t0$!%D386O1Q!%Ct+i!vA$!%Ce65O3Q1!%,A'1f4O!%C],!u9%!%C]87O1Q!%CS+!%Dn424Q1:Q!%C:/7!x2$2Q2R!xC,O3Q26f0Q27!%<4$8f6!#~=$!ul-002!%Bo%!#6n51!$3k,8f6Q1qf5!$n;&t!$o041!%$`\=!|o+K!v6$!%$`&IQ1g!sC$!%$S$!s0$!%@{9Q2L!sm%Af=O1f4Q2Mf=!%@q+!$:Gu!$7M55!$qT%dQ4J!%@<1iQ!%<7$!$d//1q!%<P,!sS$kO3S4L!%@/'s!$6f$6!$6f&!sg$U!sU$!$?f+3^Q1qQ!s\+!$hG$!s81O3!zM%!#fC7!#UB&Q3b!}0&!$od9!sQ:]!sQL!~1,0O2S4M!s_=4!$pj$4HQ2bQ4I!$r|%!%V{1!t3-!%>i$hQ2f!#WM6!t[-f!t[+!tM=!~^$i!~%3!s?$!tS$2!tS1n!~5'!t1&i!t1F!u+&m!sN+!u+7!#b?$kQ1qQ2_!s9%!}I=2_!$rLi!}:2v!}:88!}:H!$s%'!#:?$=!%Xl$f!sn&f7O2!$s=~!$s=7!vt,2<Q2>!%=237O!$s73{!%=h,2!u%&S4N!~:+2!%<_/!%<R$8!vO+!s0$!%<R?!$Ez,NQ36Q2|!~T%8!~T'!si$U!s,$!$Ez23^Q2{!s^%!$sw%!s4+O3f7O!#twwk!$vC$!#jy$!#5]5!u}$o!$E}1<f:Q3=f9!$t0%!%<F+3!vq&!$F4d!#9C$A!#9C%!w[0GQ1g!s@$!w[%!s0$!%:m9!#7H0!zw$A!#B8$O!u+&A!%:b$!xw&PQ3MQ3xQ4O!%:N/A!%:N$!%:K&A!x;'A!$GQ33_Q4OQ!sn$!$GQ~!$GQ~!$GQ~!$GQ~!$GQ~!$GQ~!$GQ~!$GQJO2Q!%g%%BO1S4QO1g03;>!s5$O6Q2ZQ!s:%5DB!s:+k!s:'Ed!s:+a!s:'GE!s:+W!s:&4<@!s:+X!sN'Hh!s:'1b!s:'JN!s:+y!s:'L3!sb+;!s:'MZ!s:+o!s:'O?!s:'3N!s:'Pg!s:&g03\`f3f1Q4QO3g05RMQ1Bf3f1O3O6!#Xu$g05T1Q4Qf3f2f1f0O5g05U!s5,4O3epB0123i2e2s!$Jy$!s8%Ki2f4seg!s:%fo").
Qed.

Lemma sym_step_know : forall segs i ss scr ss' scs scr',
  sym_step segs i ss scr = SOk ss' scs scr' -> s_know ss' = s_know ss.
Proof.
  intros segs i ss scr ss' scs scr' H. unfold sym_step, sym_read in H.
  destruct i; try discriminate;
  repeat (lazymatch type of H with
          | SOk _ _ _ = SOk _ _ _ => injection H as <- _ _
          | (match ?x with _ => _ end) = _ => destruct x
          | (let (_, _) := ?x in _) = _ => destruct x
          | (if ?x then _ else _) = _ => destruct x
          end); try discriminate; try reflexivity.
Qed.

Section WithSegs.
Variable segs : list Segment.

Definition zf_coversB (bc : bctx) (rb : expr) (rk : Z) (n : nat) (kb : expr) (kk : Z) (len : expr) : bool :=
  (match len with
   | ELit l0 => match rel_lit rb rk (Z.of_nat n) kb kk (l0 mod 2 ^ 64)%Z with RInside _ => true | _ => false end
   | _ => false
   end) || xinsideB bc rb rk (elen n) kb kk len.

Definition kentry_overlayB (bc : bctx) (rb : expr) (rk : Z) (n : nat) (K : kentry) : bool :=
  match K with
  | KUnk (SA kb kk) len | KZero (SA kb kk) len | KFill (SA kb kk) len _ | KBlob (SA kb kk) len _ =>
      zf_coversB bc rb rk n kb kk len
  | _ => false
  end.

Definition kentry_readableB (bc : bctx) (rb : expr) (rk : Z) (n : nat) (K : kentry) : bool :=
  match K with
  | KWord (SA kb kk) w _ =>
      match rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w) with RInside _ => true | _ => false end
  | _ => kentry_overlayB bc rb rk n K
  end.

Definition kn_readableB (bc : bctx) (kn : list kentry) (rb : expr) (rk : Z) (n : nat) : bool :=
  existsb (kentry_readableB bc rb rk n) kn || know_bytes_cov segs true kn rb rk n.

Definition kn_overlayB (bc : bctx) (kn : list kentry) (rb : expr) (rk : Z) (n : nat) : bool :=
  existsb (kentry_overlayB bc rb rk n) kn || know_bytes_cov segs false kn rb rk n.

Definition x_dischargeableB (bc : bctx) (ss ss' : sym_state) (rb : option (saddr * nat * bool)) (sc : sidecond) : bool :=
  let kn := s_know ss in
  match sc with
  | SCReadBase a n sx (EVar j) =>
      (match rb with
       | Some (a', n', sx') => saddr_eqb a' a && Nat.eqb n' n && Bool.eqb sx' sx
       | None => false
       end)
      && Nat.eqb j (s_next ss) && Nat.ltb j (s_next ss') && evars_lt (s_next ss) (a_base a)
      && Nat.leb 1 n && Nat.leb n 8 && kn_readable segs (bc_fk bc) kn (a_base a) (a_off a) n
  | SCFlat a (ELit z) =>
      Z.leb 1 z && Z.leb z 8 && kn_readable segs (bc_fk bc) kn (a_base a) (a_off a) (Z.to_nat z)
  | SCStoreOk a n => Nat.leb 1 n && Nat.leb n 8 && kn_overlay segs (bc_fk bc) kn (a_base a) (a_off a) n
  | _ => false
  end%bool.

Definition x_filterB (bc : bctx) (ss ss' : sym_state) (scs : list sidecond) : list sidecond :=
  match scs with
  | [] => []
  | _ => let rb := find_readbase (s_next ss) scs in
         List.filter (fun sc => negb (x_dischargeableB bc ss ss' rb sc)) scs
  end.

Definition sym_stepXB (bc : bctx) (K : nat) (i : instr) (ss : sym_state) (scr : scripts) : stepres :=
  match sym_stepB bc segs i ss scr with
  | SOk ss' scs scr' =>
      if Nat.leb (s_next ss) (s_next ss')
      then SOk (cap_rd K i ss') (x_filterB bc ss ss' scs) scr'
      else SStop
  | SStop => SStop
  end.

Lemma zf_coversB_eqf : forall fk, zf_coversB (mkbc fk) = zf_covers fk.
Proof. intros. bcfe. unfold zf_coversB, zf_covers. autorewrite with bceq. reflexivity. Qed.
#[local] Hint Rewrite zf_coversB_eqf : bceq.
Lemma kentry_overlayB_eqf : forall fk, kentry_overlayB (mkbc fk) = kentry_overlay fk.
Proof. intros. bcfe. unfold kentry_overlayB, kentry_overlay. autorewrite with bceq. reflexivity. Qed.
#[local] Hint Rewrite kentry_overlayB_eqf : bceq.
Lemma kentry_readableB_eqf : forall fk, kentry_readableB (mkbc fk) = kentry_readable fk.
Proof. intros. bcfe. unfold kentry_readableB, kentry_readable. autorewrite with bceq. reflexivity. Qed.
#[local] Hint Rewrite kentry_readableB_eqf : bceq.
Lemma kn_readableB_eqf : forall fk, kn_readableB (mkbc fk) = kn_readable segs fk.
Proof. intros. bcfe. unfold kn_readableB, kn_readable. autorewrite with bceq. reflexivity. Qed.
#[local] Hint Rewrite kn_readableB_eqf : bceq.
Lemma kn_overlayB_eqf : forall fk, kn_overlayB (mkbc fk) = kn_overlay segs fk.
Proof. intros. bcfe. unfold kn_overlayB, kn_overlay. autorewrite with bceq. reflexivity. Qed.
#[local] Hint Rewrite kn_overlayB_eqf : bceq.

Lemma x_dischargeableB_eq : forall ss ss' rb sc,
  x_dischargeableB (mkbc (facts_of (s_know ss))) ss ss' rb sc = x_dischargeable segs ss ss' rb sc.
Proof. intros. unfold x_dischargeableB, x_dischargeable. autorewrite with bceq. reflexivity. Qed.
Lemma x_filterB_eq : forall ss ss' scs,
  x_filterB (mkbc (facts_of (s_know ss))) ss ss' scs = x_filter segs ss ss' scs.
Proof.
  intros. unfold x_filterB, x_filter. destruct scs as [|sc rest]; [reflexivity|].
  erewrite filter_ext; [reflexivity|]. intros x. rewrite x_dischargeableB_eq. reflexivity.
Qed.
Lemma cap_rd_know : forall K i ss, s_know (cap_rd K i ss) = s_know ss.
Proof.
  intros K i ss. unfold cap_rd. destruct K; [reflexivity|]. destruct (rd_of i) as [rd|]; [|reflexivity].
  destruct (bv_eqb rd 0); [reflexivity|]. destruct (esize_le (sr_get (s_regs ss) rd) (S K)); reflexivity.
Qed.
Lemma sym_stepXB_eq : forall K i ss scr,
  sym_stepXB (mkbc (facts_of (s_know ss))) K i ss scr = sym_stepX segs K i ss scr.
Proof.
  intros. unfold sym_stepXB, sym_stepX. rewrite sym_stepB_eq.
  destruct (sym_step segs i ss scr) as [ss' scs scr'|]; [|reflexivity]. rewrite x_filterB_eq. reflexivity.
Qed.
Lemma sym_stepX_know : forall K i ss scr ss' scs scr',
  sym_stepX segs K i ss scr = SOk ss' scs scr' -> s_know ss' = s_know ss.
Proof.
  intros K i ss scr ss' scs scr' H. unfold sym_stepX in H.
  destruct (sym_step segs i ss scr) as [ss1 scs1 scr1|] eqn:E; [|discriminate].
  destruct (Nat.leb (s_next ss) (s_next ss1)); [|discriminate]. injection H as <- _ _.
  rewrite cap_rd_know. exact (sym_step_know _ _ _ _ _ _ _ E).
Qed.

Fixpoint sym_execTXB_go (bc : bctx) (t : itab) (K : nat) (fuel : nat) (first : bool) (stops : list Z) (ss : sym_state) (ck : sym_state)
  : sym_state :=
  match fuel with
  | O => if s_clean ss then ss else ck
  | S f =>
      if (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool then (if s_clean ss then ss else ck) else
      match itab_lookup t (s_pc ss) with
      | None => if s_clean ss then ss else ck
      | Some i =>
          match sym_stepXB bc K i ss scr_nil with
          | SOk ss' [] _ => sym_execTXB_go bc t K f false stops ss' (if s_clean ss' then ss' else ck)
          | _ => if s_clean ss then ss else ck
          end
      end
  end.
Definition sym_execTXB (bc : bctx) (t : itab) (K : nat) (fuel : nat) (first : bool) (stops : list Z) (ss : sym_state) : sym_state :=
  sym_execTXB_go bc t K fuel first stops (clr ss) (clr ss).

Lemma sym_execTX_go_know : forall t K fuel first stops ss ck,
  s_know ck = s_know ss ->
  s_know (sym_execTX_go segs t K fuel first stops ss ck) = s_know ss.
Proof.
  intros t K fuel. induction fuel as [|f IH]; intros first stops ss ck Hck.
  - cbn. destruct (s_clean ss); [reflexivity|exact Hck].
  - cbn [sym_execTX_go].
    destruct (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool; [destruct (s_clean ss); [reflexivity|exact Hck]|].
    destruct (itab_lookup t (s_pc ss)) as [i|]; [|destruct (s_clean ss); [reflexivity|exact Hck]].
    destruct (sym_stepX segs K i ss scr_nil) as [ss' scs scr'|] eqn:E; [|destruct (s_clean ss); [reflexivity|exact Hck]].
    destruct scs; [|destruct (s_clean ss); [reflexivity|exact Hck]].
    pose proof (sym_stepX_know _ _ _ _ _ _ _ E) as HK.
    rewrite IH; [exact HK|]. destruct (s_clean ss'); [reflexivity|]. rewrite Hck, HK. reflexivity.
Qed.
Lemma sym_execTX_know : forall t K fuel first stops ss,
  s_know (sym_execTX segs t K fuel first stops ss) = s_know ss.
Proof.
  intros. unfold sym_execTX. rewrite sym_execTX_go_know; [|reflexivity]. destruct ss; reflexivity.
Qed.

Definition sym_stepXBI (bc : bctx) (kx : kix) (K : nat) (i : instr) (ss : sym_state) (scr : scripts) : stepres :=
  match sym_stepBI bc kx segs i ss scr with
  | SOk ss' scs scr' =>
      if Nat.leb (s_next ss) (s_next ss')
      then SOk (cap_rd K i ss') (x_filterB bc ss ss' scs) scr'
      else SStop
  | SStop => SStop
  end.
Lemma sym_stepXBI_eq : forall K i ss scr,
  sym_stepXBI (mkbc (facts_of (s_know ss))) (mk_kix (s_know ss)) K i ss scr = sym_stepX segs K i ss scr.
Proof.
  intros. unfold sym_stepXBI. rewrite sym_stepBI_eq. fold (sym_stepXB (mkbc (facts_of (s_know ss))) K i ss scr). apply sym_stepXB_eq.
Qed.
Fixpoint sym_execTXBI_go (bc : bctx) (kx : kix) (t : itab) (K : nat) (fuel : nat) (first : bool) (stops : list Z) (ss : sym_state) (ck : sym_state)
  : sym_state :=
  match fuel with
  | O => if s_clean ss then ss else ck
  | S f =>
      if (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool then (if s_clean ss then ss else ck) else
      match itab_lookup t (s_pc ss) with
      | None => if s_clean ss then ss else ck
      | Some i =>
          match sym_stepXBI bc kx K i ss scr_nil with
          | SOk ss' [] _ => sym_execTXBI_go bc kx t K f false stops ss' (if s_clean ss' then ss' else ck)
          | _ => if s_clean ss then ss else ck
          end
      end
  end.
Definition sym_execTXBI (bc : bctx) (kx : kix) (t : itab) (K : nat) (fuel : nat) (first : bool) (stops : list Z) (ss : sym_state) : sym_state :=
  sym_execTXBI_go bc kx t K fuel first stops (clr ss) (clr ss).
Lemma sym_execTXBI_go_eq : forall t K fuel first stops ss ck,
  sym_execTXBI_go (mkbc (facts_of (s_know ss))) (mk_kix (s_know ss)) t K fuel first stops ss ck = sym_execTX_go segs t K fuel first stops ss ck.
Proof.
  intros t K fuel. induction fuel as [|f IH]; intros first stops ss ck; [reflexivity|].
  cbn [sym_execTXBI_go sym_execTX_go].
  destruct (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool; [reflexivity|].
  destruct (itab_lookup t (s_pc ss)) as [i|]; [|reflexivity].
  rewrite sym_stepXBI_eq. destruct (sym_stepX segs K i ss scr_nil) as [ss' scs scr'|] eqn:E; [|reflexivity].
  destruct scs; [|reflexivity].
  rewrite <- (sym_stepX_know _ _ _ _ _ _ _ E). apply IH.
Qed.
Lemma sym_execTXBI_eq : forall kn0 t K fuel first stops ss,
  s_know ss = kn0 ->
  sym_execTXBI (mkbc (facts_of kn0)) (mk_kix kn0) t K fuel first stops ss = sym_execTX segs t K fuel first stops ss.
Proof.
  intros kn0 t K fuel first stops ss <-. unfold sym_execTXBI, sym_execTX.
  replace (s_know ss) with (s_know (clr ss)) by (destruct ss; reflexivity).
  apply sym_execTXBI_go_eq.
Qed.

End WithSegs.

Definition kcutB (bc : bctx) (mk : saddr -> expr -> kentry) (wb : expr) (wk : Z) (wn : expr)
           (kb : expr) (kk : Z) (len : expr) : list kentry :=
  let ws := mkAlu ALU_ADD wb (ELit wk) in
  let ks := mkAlu ALU_ADD kb (ELit kk) in

  let low :=
    if (if lin_ge0B bc [(kb, kk)] [(wb, wk)] then false
        else if lin_ge0B bc [(wb, wk)] [(kb, kk)] then lin_ge0B bc [(kb, kk); (len, 0%Z)] [(wb, wk)] else false)
    then [mk (SA kb kk) (mkAlu ALU_SUB ws ks)] else [] in
  let high :=
    if (if lin_ge0B bc [(kb, kk); (len, 0%Z)] [(wb, wk); (wn, 0%Z)]
        then if lin_ge0B bc [(wb, wk); (wn, 0%Z)] [(kb, kk)]
             then lin_ge0B bc [(ELit 0, (two64 - 1)%Z)] [(kb, kk); (len, 0%Z)]
             else false
        else false)
    then let we := mkAlu ALU_ADD ws wn in
         let '(hb, ho) := split_lit we in
         let ha := if (lin_ge0B bc [(hb, ho)] [(wb, wk); (wn, 0%Z)] && lin_ge0B bc [(wb, wk); (wn, 0%Z)] [(hb, ho)])%bool
                   then SA hb ho else SA we 0%Z in
         [mk ha (mkAlu ALU_SUB (mkAlu ALU_ADD ks len) we)]
    else [] in
  low ++ high.

Definition kzero_cutB (bc : bctx) (wb : expr) (wk : Z) (wn : expr)
           (kb : expr) (kk : Z) (len : expr) : list kentry := kcutB bc KZero wb wk wn kb kk len.

Definition kfill_cutB (bc : bctx) (c : Z) (wb : expr) (wk : Z) (wn : expr)
           (kb : expr) (kk : Z) (len : expr) : list kentry := kcutB bc (fun a n => KFill a n c) wb wk wn kb kk len.

Definition kunk_cutB (bc : bctx) (wb : expr) (wk : Z) (wn : expr)
           (kb : expr) (kk : Z) (len : expr) : list kentry := kcutB bc KUnk wb wk wn kb kk len.

Definition prune_zfB (bc : bctx) (mk : saddr -> expr -> kentry) (wb : expr) (k : Z) (w : nat)
           (K : kentry) (kb : expr) (kk : Z) (len : expr) (apart : unit -> bool) (hints : list bool)
           (diffbase : unit -> list kentry * list sidecond * list bool)
  : list kentry * list sidecond * list bool :=

  if expr_eqb kb wb then
    match len with
    | ELit l0 => (ktrim mk kb kk l0 k w, [], hints)
    | _ => if Z.leb (k + Z.of_nat w) kk then ([K], [], hints)
           else (kcutB bc mk wb k (elen w) kb kk len, [], hints)
    end
  else if apart tt then ([K], [], hints)
  else match kcutB bc mk wb k (elen w) kb kk len with
       | [] => diffbase tt
       | cut => (cut, [], hints)
       end.

Definition prune1pB (bc : bctx) (sp : sprep) (wa : saddr) (w : nat) (wv : expr) (K : kentry) (hints : list bool)
  : list kentry * list sidecond * list bool :=
  let k := a_off wa in
  let diffbase (ka : saddr) (kl : expr) :=
    let apart := ranges_apart_pB bc sp (a_base wa) k (elen w) (a_base ka) (a_off ka) kl in
    if apart then ([K], [], hints) else
    match hints with
    | true :: hs => ([K], [SCDisj wa (elen w) ka kl], hs)
    | false :: hs => ([], [], hs)
    | [] => ([], [], [])
    end in
  match K with
  | KAlign _ _ => ([K], [], hints)
  | KRange _ _ _ => ([K], [], hints)
  | KWr _ _ => ([K], [], hints)
  | KDisj _ _ _ _ => ([K], [], hints)
  | KImg lo hi =>
      match a_base wa with
      | ELit 0 =>
          let r1 := if Z.ltb lo (Z.min k hi) then [KImg lo (Z.min k hi)] else [] in
          let lo2 := Z.max lo (k + Z.of_nat w) in
          let r2 := if Z.ltb lo2 hi then [KImg lo2 hi] else [] in
          (r1 ++ r2, [], hints)
      | _ => if Z.ltb (hi - lo) (2 ^ 64) then diffbase (SA (ELit 0) lo) (ELit (hi - lo))
             else ([], [], hints)
      end
  | KZero (SA kb kk) len =>
      prune_zfB bc KZero (a_base wa) k w K kb kk len
               (fun _ => ranges_apart_pB bc sp (a_base wa) k (elen w) kb kk len) hints (fun _ => diffbase (SA kb kk) len)
  | KFill (SA kb kk) len c =>
      prune_zfB bc (fun a n => KFill a n c) (a_base wa) k w K kb kk len
               (fun _ => ranges_apart_pB bc sp (a_base wa) k (elen w) kb kk len) hints (fun _ => diffbase (SA kb kk) len)
  | KUnk (SA kb kk) len =>
      prune_zfB bc KUnk (a_base wa) k w K kb kk len
               (fun _ => ranges_apart_pB bc sp (a_base wa) k (elen w) kb kk len) hints (fun _ => diffbase (SA kb kk) len)
  | KWord (SA kb kk) w' v =>
      if expr_eqb kb (a_base wa) then
        (if (Z.leb (kk + Z.of_nat w') k || Z.leb (k + Z.of_nat w) kk)%bool
         then ([K], [], hints) else (kword_cut kb kk w' v k w, [], hints))
      else if ranges_apart_pB bc sp (a_base wa) k (elen w) kb kk (elen w') then ([K], [], hints)
      else if (Nat.eqb w 1 && Nat.eqb w' 1 && expr_eqb wv v)%bool
      then ([K], [], hints)
      else diffbase (SA kb kk) (elen w')
  | KBlob (SA kb kk) len bk =>
      if expr_eqb kb (a_base wa) then
        match len with
        | ELit l0 =>
            let l := (l0 mod 2 ^ 64)%Z in
            (if (Z.leb (kk + l) k || Z.leb (k + Z.of_nat w) kk)%bool
             then ([K], [], hints) else ([], [], hints))
        | _ => if Z.leb (k + Z.of_nat w) kk then ([K], [], hints) else ([], [], hints)
        end
      else diffbase (SA kb kk) len
  end.

Definition ranges_apart_pcB (bc : bctx) (sp : sprep) (b1 : expr) (k1 : Z) (n1 : expr)
           (br2 : option (Z * Z)) (b2 : expr) (k2 : Z) (n2 : expr) : bool :=
  match n1, n2 with
  | ELit z1, ELit z2 =>
      let m1 := zlit64 z1 in let m2 := zlit64 z2 in
      if (match sp_rng sp, br2 with
          | Some (lo1, hi1), Some (lo2, hi2) =>
              (Z.leb (hi1 + k1 + m1) (lo2 + k2) || Z.leb (hi2 + k2 + m2) (lo1 + k1))%bool
          | _, _ => false
          end) then true
      else if in_sidesB bc (sp_D sp) b2 k2 m2 then true
      else lin_apartB bc b1 k1 m1 b2 k2 m2
  | _, _ =>
    if (match sp_rng sp, br2, sp_h1 sp, xhiB bc n2 with
        | Some (lo1, hi1), Some (lo2, hi2), Some h1, Some h2 =>
            if (Z.leb (hi1 + k1 + h1) (lo2 + k2) || Z.leb (hi2 + k2 + h2) (lo1 + k1))%bool then true
            else
            if match end_hiB bc b1 k1 n1 lo1 hi1 h1 with Some e1 => Z.leb e1 (lo2 + k2) | None => false end then true
            else match end_hiB bc b2 k2 n2 lo2 hi2 h2 with Some e2 => Z.leb e2 (lo1 + k1) | None => false end
        | _, _, _, _ => false
        end) then true
    else if in_sides_xB bc (sp_Dx sp) b2 k2 n2 then true
    else if negb (shares_var b1 b2) then false
    else if lin_ge0B bc [(b2, k2)] [(b1, k1); (n1, 0%Z)] then true
    else lin_ge0B bc [(b1, k1)] [(b2, k2); (n2, 0%Z)]
  end.

Definition prune1pcB (bc : bctx) (sp : sprep) (wa : saddr) (w : nat) (wv : expr) (K : kentry) (hints : list bool)
  (br2 : option (Z * Z)) : list kentry * list sidecond * list bool :=
  let k := a_off wa in
  let diffbase (ka : saddr) (kl : expr) :=
    let apart := ranges_apart_pcB bc sp (a_base wa) k (elen w) br2 (a_base ka) (a_off ka) kl in
    if apart then ([K], [], hints) else
    match hints with
    | true :: hs => ([K], [SCDisj wa (elen w) ka kl], hs)
    | false :: hs => ([], [], hs)
    | [] => ([], [], [])
    end in
  match K with
  | KAlign _ _ | KRange _ _ _ | KWr _ _ | KDisj _ _ _ _ | KImg _ _ => prune1pB bc sp wa w wv K hints
  | KZero (SA kb kk) len =>
      if expr_eqb kb (a_base wa) then prune1pB bc sp wa w wv K hints
      else if ranges_apart_pcB bc sp (a_base wa) k (elen w) br2 kb kk len then ([K], [], hints)
      else match kzero_cutB bc (a_base wa) k (elen w) kb kk len with
           | [] => diffbase (SA kb kk) len
           | cut => (cut, [], hints)
           end
  | KFill (SA kb kk) len c =>
      if expr_eqb kb (a_base wa) then prune1pB bc sp wa w wv K hints
      else if ranges_apart_pcB bc sp (a_base wa) k (elen w) br2 kb kk len then ([K], [], hints)
      else match kfill_cutB bc c (a_base wa) k (elen w) kb kk len with
           | [] => diffbase (SA kb kk) len
           | cut => (cut, [], hints)
           end
  | KUnk (SA kb kk) len =>
      if expr_eqb kb (a_base wa) then prune1pB bc sp wa w wv K hints
      else if ranges_apart_pcB bc sp (a_base wa) k (elen w) br2 kb kk len then ([K], [], hints)
      else match kunk_cutB bc (a_base wa) k (elen w) kb kk len with
           | [] => diffbase (SA kb kk) len
           | cut => (cut, [], hints)
           end
  | KWord (SA kb kk) w' v =>
      if expr_eqb kb (a_base wa) then prune1pB bc sp wa w wv K hints
      else if ranges_apart_pcB bc sp (a_base wa) k (elen w) br2 kb kk (elen w') then ([K], [], hints)
      else if (Nat.eqb w 1 && Nat.eqb w' 1 && expr_eqb wv v)%bool
      then ([K], [], hints)
      else diffbase (SA kb kk) (elen w')
  | KBlob (SA kb kk) len bk =>
      if expr_eqb kb (a_base wa) then prune1pB bc sp wa w wv K hints
      else diffbase (SA kb kk) len
  end.

Fixpoint prunepcB (bc : bctx) (sp : sprep) (wa : saddr) (w : nat) (wv : expr) (kn : list kentry) (hints : list bool)
  (cache : list (expr * option (Z * Z))) : list kentry * list sidecond * list bool :=
  match kn with
  | [] => ([], [], hints)
  | K :: rest =>
      let '(br2, cache') :=
        match kbase K with
        | Some kb => match br_lookup cache kb with
                     | Some r => (r, cache)
                     | None => let r := base_rangeB bc kb in (r, (kb, r) :: cache)
                     end
        | None => (None, cache)
        end in
      let '(kept, scs1, hs1) := prune1pcB bc sp wa w wv K hints br2 in
      let '(r, scs2, hs2) := prunepcB bc sp wa w wv rest hs1 cache' in
      (kept ++ r, scs1 ++ scs2, hs2)
  end.

Lemma kcutB_eqf : forall fk, kcutB (mkbc fk) = (fun mk => kcut mk fk).
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##FDp%1p'2g0000S10g000PS11O1g001mS12g0166S13g002oS14Q11pB1000!s+%S15Q14g004JS16Q14!s%$!s/%0Q11O1i203lenpB1120S17i212kk!s5$1S18i222kb!s5$2S19i232w!sS%3S1:i242w!sS%4S1;i252w!sS%5g05VnS1<g006hS1=f0O1O1Q15g05XJS1>f0f1O2S1?i262mkpB0126Q15Q12!tm$;Q1<Q1=f1O1f0O2Q1?!s=$2!u5$:!sC&2O1f1f0O3Q1>f1f2!s1%6!sj'9!sM&3O1f2!sO$4Q1>f2f3!s3'4!sQ'8!sQ&4O1f3!sS&5Q1>f3f4!s5,!tO+7!sU&5O1f4!sW+6Q1>f4f5!s7/!t[+!w6%!s^&6O1f5!s`-7Q1>f5f6!s914g009^g00e:S1@Q1@g00>TS1Ai273neg!w1$7i283pos!s3$8S1Bg00c^S1Cf7O1Q!s5$=XS1D!tP'g03ihS1EQ11Q1A!tf,AQ1Af0g00\DS1Fg00:<S1G!yG%O2S1Hg00\dS1I!s9%f3f2O4S1Jg00]DS1KQ1HO1S1LO3S1MQ1FQ1HQ!sS+6f5O4S1NQ!sF%OO2g00BCS1P!tG'Q1OQ1MO2f0!sb'J!sk31g00?QS1QO4!sn$O3S1RQ1OO2Q1Pn010!s#$20000!s401!so$1f7g03OPS1S!u2$!tP$cS1Tg05YcS1UQ1Tg00D=S1Vf6g00DiS1Wf5O1O3S1XQ1TQ1Vf3Q1Wf2O1O3O3O2Q1K!v\$O3S1Y!s3'!tX1!w&6Q1R!uQ'N!uZ34Q!uU0ZO2!s\,Z!v?2!sZ&Q1WQ1QO1g01_2g00@ig01P;g01Q>O1O2!su&S1[Q1R!vJ6!s71100Q!xe'!yI,5ZOS1\!uz%Q1Xf4O3O1S1]!vx&9!ts$3g01n0S1^f2!x%4!|}%!tU$_!sC38f7O4!yH4!v#1`O2f2Q1`Q1_O2O2Q1S!sz$2S1aQ1S!tg'!wi$8Q1Wf7O1O3f6O3S1bQ1QO2S1c!um3TQ!xc$!s`,5Q1Wf4!x=%df!tF$eQ1bO3S1f!x[/i291xi2:2hbi2;2hon200112900012112:12;!x}6100O3Q!}19Q1Cf8Q1MQ1OO3Q!{~'!s<&!|%$3!s3&R!sI'!{YA!zNK!s|,ZO3!s90Z!tD/!yS$3!ySVQ!y<3Q1^Q1Cf:Q1_Q1`!t/%:!xI&!|b$aQ!wr5!wF0!w5OO3i2<1bpB012<g00Ff!tg,!wO<7!zL32f1O4S1g!{%&h!sF35f4O4S1i!sF&j!x127Q1jQ1h!ub%!t'+g!sl30!{Z1kQ!so&!#52E6Q1S!tt$2!{>'d!{;&2Q1Wf1!#4`4!y5N7Q1k!tz'i!u'33!u'1l!y[/7Q1l!un/[Q1k!y[Z\Q1eO!ud'8!y`09Q!#3Z47f6!#3Z45!ty1m!tf%9Q1m!z:/!#3T07Q1Wf6O1O3f5O3S1nQ1QO2!#3QC4Q1Wf3!s]$2O3Q1n!wC1!{$P2g00ZeQ1=f7O!#D&$k;!s1$6Q!#=m+!#??%7O1f6!#?A/8Q1>f6f7!s;1O3ei2=2x5!|#$=O5i2>2x4!s4$>O5i2?2x3!s4$?O5i2@2x2!s4$@O5i2A2x1!s4$AO5i2B2x0!s4$BO!st%9O5i2C2f!#C[$Co").
Qed.
#[export] Hint Rewrite kcutB_eqf : bceq.
Lemma kzero_cutB_eqf : forall fk, kzero_cutB (mkbc fk) = kzero_cut fk.
Proof. intros. bcfe. unfold kzero_cutB, kzero_cut. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite kzero_cutB_eqf : bceq.
Lemma kfill_cutB_eqf : forall fk, kfill_cutB (mkbc fk) = (fun c => kfill_cut c fk).
Proof. intros. bcfe. unfold kfill_cutB, kfill_cut. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite kfill_cutB_eqf : bceq.
Lemma kunk_cutB_eqf : forall fk, kunk_cutB (mkbc fk) = kunk_cut fk.
Proof. intros. bcfe. unfold kunk_cutB, kunk_cut. autorewrite with bceq. reflexivity. Qed.
#[export] Hint Rewrite kunk_cutB_eqf : bceq.
Lemma prune_zfB_eqf : forall fk, prune_zfB (mkbc fk) = (fun mk => prune_zf mk fk).
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##PXp%1p'2g0000S10g000PS11O1g001mS12g0166g002oS13Q11pB1000!s+%S14Q13g004JS15g01QcS16Q11Q13Q15!sB$5[mS17g00>TS18!s^%Q10Q18O1Q!s?$:<S19Q19!s<$1O1Q10g03=fS1:O1O2S1;!sV'O2S1<!tI'=Q1<i208diffbasepB1120S1>i215hints!s8$1S1?i225apart!s8$2S1@i233len!s6$3S1Ai242kk!s5$4S1Bi252kb!s5$5S1Ci261K!s4$6S1Di271w!s4$7S1Ei281!s_%8S1Fi292w!s_%9g05\MS1Gg006hS1Hf0O!uT$4g05]mS1If0f!uI$Ji2:2mkpB012:Q14Q12!v_$FQ1GQ1Hf1O1f0O2Q1J!s=$2!vy$E!sC&2O1f1f0O3Q1If1f2!s1%5!sM$6Q1D!sM&3O1f2!sO$4Q1If2f3!s3'6!sQ$1Q1C!sQ&4O1f3!sS&5Q1If3f4!s5,1!tl'B!sU&5O1f4!sW+6Q1If4f5!s7/!u&+A!sY&6O1f5!s[-7Q1If5f6!s915!t8'@!s]&7O1f6!s_08Q1If6f7!s;3!t@%7Q!z/,?!sj&8O1f7!sl29Q1If7f8!s=5!sh/2!zt,>!ss&9O1f8!su4:Q1If8f9!s?7!sh'2Q!z~$!sn&:O1f9!sp6;Q1If9f:!sA9=g009^!yF$!||&!s/-!|Y%!{F%!{=%!{4%i2;2w!{^%;i2<2w!zz%<!zq%!s+$:S1K!zd%XJS1Lf0f<O2!z['Kg00=XS1M!u4$8Q1<g030dS1Nf6f:O2S1O!tN$<f4g00\dS1PQ!}w,Q1P!~D-Q1:O1g05_JS1Qf<!uZ$0f:f9O6g00]DS1R!sI$O4f3O4S1S!t?'0?4S1Tg00?oS1Uf:g03GDS1Vf9O1O2f6O2S1WQ!tHE0\DS1XQ11f8Q1R!sC$O3Q!tD2Y!soDf1f<f;!tU$LXS1Z!y-$!ww$O7!st1n010!s#$20!yj$8!vd$TQ1Uf<Q1Vf;!u6$8O2S1[!tEDQ!u1%:!u185O4S1\!u1E3f>f=f<Q1Zf;!zD'!u+05!u+3S1]Q!s%,!u8-=Q1Vf<!u8$9O2S1^!u8K;!u886O4S1_!u8E4f?f>f=Q1Zf<O1f:f9f8!u806!u85`Q1`i2=2l0i2>1ni2?2opi2@1ai2A1bi2B2sxi2C2loi2D1ei2E2k0i2F1in0112300081012=1112>3112?12@12A!s1D4112B12C12>12D!s4&E12F12>!vm%f3g05`dS1a!ug&!vaF7!va82O4S1b!sY%Q1<f0f;f:f9Q1Zf8!#6J&O7f1Q!t9O1!#9X$!t3'S1cf4O4S1di2G1xi2H1ln10112G!w6%20!uV$H!wJ1!s4-101!y^'!#3B'Q!~K'Q1WQ!}9FQ1Lf<f=f;f:Q!}708!}7G[Q!|9FQ1Lf>f?!|<58!|<AeQ!s%,!t=%^Q!{>FQ1Lf?f@!{A58!{AAfQ1f!zb~!zb+!yJ&!yt,Q1Lf;f<!yw58S1g!yz+d!y2TO3pB012Hg00Ff!#9l'Q1Nf5f9O!#>`$!t^$!voDQf;!ta$0!vf$6!|71!#4y/9Q1Vf8O1O2f5O2!u\$!t+Dg!sv1!#89=;Q1Vf:!t+$7O2!}-K9!~A84O4!yaH=f>f<f;Q1Zf:!#@D&!ya04!ya5hQ!s%,eQ1e!ym~!ym'2!#49O6!v181O4!zS0:f;f9f8Q1Zf7!#EO&O8f0!t98cf3O4!zbU2g05VnQ1Hf;O1O1g05aD!s1$6Q!#Aa%G!sC&!}|%!#CV3<Q1I!tx'!sC5O3ei2I2x9!{q$IO5i2J2x8!s4$JO5i2K2x7!s4$KO5i2L2x6!s4$LO5i2M2x5!s4$MO5i2N2x4!s4$NO5i2O2x!|m%OO5i2P2x!#Co$PO5i2Q2x1!s4$QO5i2R2x0!s4$RO!st%GO5i2S2f!#K~$So").
Qed.
#[export] Hint Rewrite prune_zfB_eqf : bceq.
Lemma prune1pB_eqf : forall fk, prune1pB (mkbc fk) = prune1p fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "#$Wgp%1p%2p%3p'2g0000S10g000PS11O1g001mS12g011QS13g0166S14g01QcS15g002oS16Q11Q!s^$>TS17!s^$:<S18Q18Q10Q11O!sF%3=fS19O1O2S1:!s@$7!s3%;i205hintspB1120S1<i211K!s4$1S1=i222wv!s5$2S1>i231w!s4$3S1?i242wa!s5$4g05bdS1@g006hS1Af0O!u?$5dCS1Bf0O1Q13Q12Q14Q1?Q1@Q1Af1O1f0O2Q1Bf!s/&4!sI$5Q1>!sI&2O1!sB$3Q1Bf2!s1'5!sM$6Q1=!sM&3O1!sD&4Q1Bf3!s3,6!sQ$1Q1<!sQ&4O1!sF+5Q1Bf4!s5/1!sU$!v@%Q1;!sZ&5O1!sM-6Q1Bf5!s71!sX%g009^S1C!u?$6Q11pB1000!s+%S1DQ16g004JS1E!u;$1!sL$E!s=$5[mS1FQ17!sT%!tS,FQ1;!s:';i258diffbase!w@$5!x$%i265apart!s5$6i273len!s3$7i282kk!s2$8i292kb!s2$9!xT%!x=%i2:1!sI%:i2;2w!sI%;i2<2m!s>%<S1GQ1Dg05]mS1Hf0f7O2pB012<Q1Gg00=XS1I!vR$1Q1;f!x<%!s-$7Q1;g030dS1Jf1g03d:S1Kf:!zC%L!sG'0TjS1Mg00?4S1Ng00?oS1Of0g03GDS1Pf3!sW%Qg03eUS1R!sh%Q1NQ1OQ!s5%Q1Pf!{P&Sf0O2O2g00\dS1TQ!{a,Q1T!|--Q19!x$$\DS1UQ11f7g00]DS1V!sH$O3S1WQ1V!sM$O4f6O4S1XQ!swE5e_S1Yf1f0f3f2!tn&f9O6!ss1n010!s#$2!~f%Z!v,'12mS1[Q1Af<O1f;Q!vP%!sn&g03LXS1\f9!|/%Q1\!v=$8Q1X!sg+n0S1]Q1]g05g=S1^f9g044PS1_g05g]S1`!v^%^f3Q1_Q!s5%S1aO2Q1Jf8f2O2O2S1b!sz+Q!t^<Q!tY%Q1Kg03OPS1c!~1%S1dO1S1eQ1RQ!s1%f!ty10!t$%f6!vpDQ!wW&!v],S1g!s3$7!s3%h!sq&1!sqF!xW$9Q!xR-i!s;$9g05h<S1jf<Q1\f;O1Q1cf3f!v#$kQ1\f5O1O4!tR+3O4!#3n$!t@1gf0O4S1li2=1bn0112=!xP'i2>2hsn10112!xe&2112=12>S1m!sR$6!sR&1!y20!s4=101i2?1a!sc$?000121129128!}:&1f4g05i[S1nQ1K!wo%R!yQ$8f6!z`$2Q1F!xLDf2f1f3O8pB!zi%of5!s]$!y1KQ1cf2f!yz$pO1S1q!y+$!s1$rf3!y#5!x?O!x,&Q!x$24f3O2S1sf5!w{7l!wa1!w[:t!w[1!ut'uO;!w7<!#5K%Q1LQ16Q1;f3!s7'M!#4]$f1g01O>f0g01O^g01P;S1vg01PYS1wg01Q>S1xO!uY$vQ1w!s%4!sB$!s$-2S1y!}e%zQ1Rf;!#5p0!v+$P!#6-$!wG%{O2!|5K8!|5/|!#4l,7O4S1}!{b5!s>$~!#5/0!uv'{Q1}Q!sC;!t}'=!t}%<!uN$20f3!t{M:!t{-2!#32,f9O4S2!sm4g!s>%3!#7+124Q!s%+!tj2>!tj%=!vi$4!tgM;!tg,!td-:!#3B6:!#8d325Q25i2@2l0i2A1ni2B2opi2C2sxi2D2loi2E1ei2F2k0i2G1i!zY$700081112@1112A3112B12?12=!s1D4112C12D12A12E!s4&F12G12AS26!~SLeQ1f!~:xk!~1^27!#6f;1!s4$!~446!ud$Kf!tq$EQ1;f0!u/Dg03ihS28Q11!uc$!sD%g00@LS29f2g05k8S2:Q1Rf8O1!}N$2;O2!yG%g05kUS2<f2Q!s;%!yT01O1!|Q6!tN&29g05m2S2=f2!zt&8!zt%7O1O2O2S2>f1!t7'Q2<Q!s6'!t2A!zx04O4S2?!xv&29g01_2S2@f2f3O2S2AQ1yO2S2B!y@0;O!}X$!#9y-Q1\!tl%KQ1cg00DiS2Cg00?QS2DO1!st%EO1S2FQ1RQ!s1%GQ2CQ2AO1S2HO8!}9K6!~z/I!uB-5O4S2J!z^,5!z^Q|!z^,;Q1\!{f%c!tq$DO1f5O2S2K!s5$@f4!s5%LO1S2M!{#]N!{#1!#3J4!uI$O!{?00S2PQ2Pi2H1zi2I1p!sj$H0003011112I!s'$!xA+Q2@f1f!yE$Q!x<&R!x<0:O1f9Q1K!x-%!y{&\!|2%K!ux/!sj$SO1S2T!x2$!s1$U!sE$QO1S2V!x2M5!#6E7!zK$W!x/,4!x/QW!x/,:!#4h'!u5,4O2S2X!x/&3!s5%YO1S2Z!x/][!x/C!uI$\!x/1!wa-Y!wX&]!#70KKQ2XO1S2^!wI$!s1$_Q2Z!#BUv!vX+6O2S2`!vX&5f6O2O1S2a!vU]b!vUC6O4S2c!{^3dQ!s%+!va,L!va&e!va0=O1f<Q1K!uA%!#Aq%!~2&KQ2KO1S2f!va$!s1$gQ2MO8Q1}!va,7!vaP21!va,=Q1\f<!va17O2S2h!va&6f7!va%i!va]j!va3~!vL3kQ2ki2J1xi2K3lo0!sW$J!#?2&H!#?2ZK!#?26!~VK4!~V83O4S2lQ2WQ2lQ2J!#HL&f5!#Yx$g05mOf1f0f4O3pB012A!s+$?S2m!|41f9f7!#TY$!#Lw+!xx=f2f1f4!#Lw&f6!#Lt2!yZ?qQ1rf4!yIvsf6!y']n!y'1!uO%!#LO=!#P`$nlS2o!#P`<of5Q!#M=8i2L2w'i2M1vi2N2bki2O2hii2P1mi2Q2a1i2R2n1i2S2a2i2T2n2i2U1c!sq$1000:31!ys$L12M2!s1%7!s9&712N2112D12O2012E12P3!s-%!s9'?12A4012Q12R12S12T!sb,U!su'!#]_8Q1LQ!#ZC,4SS2pf<!#S8:!#Z97Q!#YI-!sd>!#Gd$!sf1!#Ux[!x9=Q1HQ1n!tR%!x79F!tt?!#Ul12q!#Ul-!uT@!{q$!#J:&!#Sl82rO<!u0<!wX-!#KX'!vmD!t?'!#Izh!#G$+B!tO,;!#Fb:2FQ2GQ2HO8Q2JQ!#CK3!#C64sQ2s!sK$!#C+;R!tE,:!#Bk:2TQ2UQ2VO8Q2WQ!#?a3!#?L:]!vqF2^Q!#?+,!#=53!#<x4tQ!s%+!t+&e!t5,=!#64:2fQ!#<X,!#:aEuQ2u!sK$!#:Uz!#9l5Q1HQ2m!u9%!#9P:!u[>!#9K<!v8?!#9F/!#7m9<!~ZA2o!~Z>!~,$!}<9!#72~!#722S2v!#=X%IQ1CQ13!#pH'!s/-7pB112Ti2V2k2!s2$Vi2W2b!s2%W!s+$Ri2X2k!#o\$Xi2Y2b!s2%Yi2Z2sp!s2$ZS2wQ2pf6O1Q2wQ!#o<=!#8[-f5!#8SE7!#8S7!sa<!#8P07!#8P~!#8PA!uT=!#8M$7!#7W&x!#8M,!uN>!#8J%7!#8J>y!#8JP!vdB!t<'!#8Gyf4!#8DC7!#8DIzQ2z!#8DGf3!#8AC7!#8AV!vh=!#8>'7!#8>I{Q!s%+!#8>0f6!#8;C7!#8;I|Q2|!#8;~!#8;Y!uX<!#88%7!#883!v2=!#85&7!#85zxf5Q!}#9!#85~!#852Q!#85'=g00Ff!#6w+1!~V3Jf1!uD&O2S2}!s='!#pn$Q!uX&!#oj-!un$Pf8O1O2!#~Y$!x=$!#Q5C!#}Y/!vT$!#}Y/5!#ks2!{N'!#D6<!#J402J!u2']!s%$^f8!#||+Q!#||&7!#||$!sT,!#E>>!#JV1!#car!#{N>!#P}F!#6~;!#:_b:!#5c0f7f5!#L1/!wW<!#L11~f4!#B\/!w/=!#L1'!w&s!#zP]!~{7S30!#<;E2}!#zM8z!#55%!|]&Sf1O2S3!s5$X!#8B0!{f,31!sC>!}K+<O!}K$;!}K$!#x5Hi!}3-8O!#v=58!#v=332Q!s%+!tO+20f4O2Q22Q!#xM333Q33!vL$!#v@y!}zK!yqxk!yqk!#ApL6O!#v5LQ!#v02Q29f2Q!#u~$7!#u~%34!#tm,f2Q!s6%!#uyNQ!#ut,!tW$Pf6!#ut%35!#ut0!s6'!#utM3O!#~w&!#Uo-!#TP<!#Uo,!#o,p2KQ!#sn\!x]1!#Dd3S36Q36!sK$!#WFF9f8Q!#Gl&!w:&\!#Mz$!#WF,l!ut,3!#dCPI!ut,9!|S'2XQ!#q[\!ut2!#3n33!#3n/!#Y/8!#[Q<!#Y/+!~>r2`Q!#pp\!x`3!#Kb237Q!s%+!u[&!#Z^,!#[m<!#Z^,!#ssp2hQ!#os\!ud3!#L+238Q3!#F~$!#od~!#odE3!#4'1!#3k$2O4S39Q2lQ39Q2W!#Ka1!#Ic:3!#fNF!#\v+!#fKO4!#yDu!#o>]!xN1!#M=K!#Du<2~f4Q!#B%8!s8$!#M=~!#M=,O2!#so%6!$S+$60I!s1$6g05\M!s?/23!s?%!#][&@!sC&!$Q6/7Q1Bf6!s91O3ei2[2x4pB012[O5i2\2x!#NZ$\O5i2]2x!$N}$]O5i2^2x1!s4$^O5i2_2x0!s4$_O5!s-$JO5i2`2fk!s4$`o").
Qed.
#[export] Hint Rewrite prune1pB_eqf : bceq.
Lemma ranges_apart_pcB_eqf : forall fk, ranges_apart_pcB (mkbc fk) = ranges_apart_pc fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "#%3ep%1p%2p%3p'2g0000S10g000PO1g001mS11g011QS12g002oS13g004JS14Q!s1%hS15g00:<S16Q14Q14O2S17O1S18Q13Q!sO'>TS19i202n2pB1120i212k!s2%1S1:i222b!s5%2S1;i233br!s6%3S1<i242n1!s5$4S1=i252k!s5%5S1>i262b!s5%6g063WS1?g006hS1@f0O1O1g065>S1Af0O1Q12Q11!tk$>Q1?Q1@f1O1f0O2Q1Af!s/&3!sI$4Q1=!sI&2O1!sB$3Q1Af2!s1'4!sp'<!sM&3O1!sD&4Q1Af3!s3,!sx%8Q1;!sQ&4O1!sF+5Q1Af4!s5/8!t$':!sU&5O1!sH-6Q1Af5!s71!u&+3Q19!w+%!sb&6O1!sS07Q1Af6!s93!uC+9!s]&7O1!sL28Q1Af7!s;53g009^S1BQ10Q16g0166Q13O2O1S1CQ1;i271D!tb$7S1Dg017RS1Ef8O1Q1Dg00=XS1F!tH$3Q19f5!s-&2!s9$9Q15Q17Q19g0191S1Gf:O1Q!z0'Q19f0!sI+f9!s?1g00TjS1Hg00?4S1Ig00?oS1JQ1Jf3f>O2S1Kg00PRS1Lf7O1O2Q1Jf1f:O2O2Q1IQ!sQ%0f:O2Q1Lf6!sI'4!sc%MO2O2i282p0i293lo2i2:3hi2n200112800012012912:g00BCS1Nn101123000210!sJ$i2;1pi2<3lo1i2=3hi1!sg&;!sg'<12=Q1Ni2>1x!sg%>!sg';00S1Og00UGS1P!vS%g01:LS1QQ1@f;O1g01;lS1Rf:!x{%Q1L!|&$5Q1Pg01=ES1S!sQ&f9f8Q1L!{}$!sP-7S1Tn010!s#$20000!s41!wr2Q!wmP!s?$4!u,%>fS1Uf@O1!s;-0SOS1VQ1@fBO!wc$S1W!t?'H!wm,5f@O2f!wh&3f<!x312f<O2!~?%Jf6f@O2O2O2S1XQ!vS'!t@/5JS1YQ1@fCO1fAf@f?!{_$1O7Q1If0!xr%=O2S1ZO2S1[!wb$?2e1!wc2?00!t-$!t$&Q!s{,=f<f;!|V$0!s{-7fA!te%\!sx$@2e2!sx2@!wA3!wO3Ni2A2h!s]0112A!sA&B2h1!sA2B00!zn01!zn%Q!zi1!sE%!zV01!zV+!sx2!zQ$]!vw+f2g01@@S1^!z?'f3O4!sE+g00XhS1_g00YFS1`f9f5!#3D$aQ1N!sJ+ZeS1b!{7+0\DS1c!y^$3!#9p%dg00\dS1e!s9%f5f4O4S1fg00]DQ1dO1S1gO3S1hQ1cQ1dQ!sP+9f8O4S1i!s>37g00?QS1jO4Q1gO3O3S1kO3!u0$!tY'!sZ'i!sH$S1l!s7'f!st33Q!so0mO3!x7>1S1n!s71!s41!}#6<!}#=;!}#:Q1UfB!|z-Q!|u%DO1f<O2S1o!|u8B!|u'K!|o1>!|o/B!|o'p!|o5!{m&EO1fCfBfA!|j6?!sc%q!ys2!|a<EO1f?f>f=!|a6C!sr%r!sr5!|[E!|U8!|O~!|O-s!|O,4Q1^f<O1!#<n$!|J-Q1_Q1`f;f7!|@%t!|@+!z`&=!z`,!{<+f6O4S1u!zo&v!sF3;f:O4S1w!|44!z~1x!{o/!t5-w!s~&y!s7'u!so35!so1z!{oC{!{o?S1|Q!s%,!{{4=!{{=<!{{>C!{{5EO1!#8@$}!{{8C!#9r-?!#9r2?!|%/C!|%'~!|%<FO1fD!|'$!|%5@!sc$20!|%KFO1f@!|'$!|%5D!sr%1!|%~!|%v22!|%,5Q1^f=O1f8!{?%!|%3<f8!|%$23!|%3>!|%58f7O4S2!zZ%S25!sF3<f;O4S26!s>3:!{8027!|%/!t5,26!s~&8!s7'4!so36!so19!|%B2:!|%@2;Q2;i2C2z2i2D1ni2E2opi2F1ai2G1bi2H2sxi2I2loi2J1ei2K1ki2L1in011!t@$81112C1112D3112E12F12G!s1D4112H12I12D12J!s4&K12L12D!}]69!}]=8!}]>?!}]5AO1f9O2S2<!}]8?!}]/;!}]3;!}]/?!}]&2=!}]<B!|i+!}]5<!sc%>!}]KBO1f<f;f:!}]6!~Q&?!}]~!}]w@!}],1Q1^f9!#Q~&!}]58f4!}]%A!}]3:!}]54f3O4S2B!|]&CQ29!}$/:O1Q!}r+2B!sd32!|r1D!|rCE!|r?!{26;!{2=:!{2>A!{25CO1f;O2S2F!{28A!{2/=O2S2G!{51=!{5/A!{5'H!{5<DO1fBfAf@!{52MO2S2I!{/KDO1f>f=f<!{/6B!tQ%J!{/~!{/wK!{/,3Q1^f;!#Xl&!{/5:f6!{/%L!{/3<!{/56f5O4S2M!{/&N!#9N3f9O4S2O!#:F3!{%1P!{d/!t5,2O!s~&Q!s7'M!|X4!so1R!{rCS!#9f@TQ!s%+1|Q1|i2M2z1n01124!#9B&M!#9Bq!#[{8O!w^+g01AZS2Uf;Q!#XP5S2V!#XS$C7S2Wf;!#XN:!zZA!~b4!#XKUQ!#XF4`dS2XfB!#\m$!t2%!#WU88CS2YfC!#WP2[!}iE!s]$!#W21\!}TTS2Z!}W~!}WD!v2-Ef;Q!#Vf/5S2[!sF-!#VQ/c^S2\f;Q1hQ!#U-&!s6%lQ!#TMB!{`3]!s73^!y+6!#TPf2XfDf<!y#,!#Se62YfE!#S`2q!xzHE!#SK2!#S;TS2_!xz~!xzQ=!#S>05S2`!sF-!#S3,2\f=Q1vQ!#R4&!s6%yQ!#QSB!xd3a!s73bQ!s%+!x~5!#QSf2XfEf=!x~,~!x~9F!#P]1!#PMF!s]$!#PH0!#P8US2c!x~~!x~Q>!#P;05S2d!sF,!#P0-2\f>Q25Q!#O1&!s6%8Q!#NPB!xm3e!s73fQ2f!#Mr~!#Mry2XfAf9!y|+!#M%72YfB!#L|1!#LlF!s]$!#Lg0!#LWUS2g!y|~!y|Q:!#LZ05S2h!y|-A!y|0:Q!#L,,!s6%5Q!#KZB!yk3i!s73jQ!xu5!#K]f2XfCf;!xu,H!xu9D!#Jd1!#JZF!s]$!#JU0!#JEUS2k!xu~!xuQ<!#JH05S2l!xu-L!xu0<Q2NQ!#I>&!s6%QQ!#H]B!xd3m!s73nQ!s%,bQ2b!#HW~S2oO3pB012GQ1BQ1C!#K$$!xL%!$#x$!$'x$!$'o%2p!#~Q%2qQ2Uf8O1Q2qQ!#~G?!#IJ+f2!#IB5!#NI$!#zEG!#tJ+Q!#DL%!#p{1S2r!s71!s`'!#k[+Q!#?2%!#hl1S2s!s73tQ!s%+!s`&!#cF+Q!#9x$!#`W2S2u!s73vQ2v!#90~!#90%!#ZS,Q!#4f$!#XO2S2w!v:8!#S+,Q!{Q%!#P=2S2x!s73yQ!s%,tQ2t!#P:~Q!za2!z^%!zd+4!#4;$O!z`%B!s+$=!s+$<!s+$!$-B$K!s+$GS2zQ2Y!zu%z!zuKQ2V!zbES2{!s`'!#P_pQ!$%l+!#PT5f:!#PL/6!#PLFf:!#PI/6!#PIV!#7U~!#7UF!~G;!#Nuq!#|9+!#No5f<!#Nl/6!#NlFf<!#Ni/6Q!#z~~!#z~u!wB$!#6%3|Q!s%+!wN5!#wrg!#wd'!#M?5f=!#M</6!#M<Ff=!#M9/6Q!#vK~!#vKu!wN$!#9c3}Q2}!#Km~!#Kmz!#rS&!#Kg6f9!#Kd/6!#KdFf9!#Ka/6Q!#q:~!#q:u!xL$w!#58C!#J:g!#nc&!#J46f;!#J1/6!#J1Ff;!#J-/6Q!#mM~!#mMu!wB$!#A#3~Q!s%,|Q2|!#A#~Q2oO3i2N1opB012NQ1Bg00e:S30Q30Q19i2O3negpB112Oi2P3pos!s3$PS31Q2\f8O1Q31!#@n9!#@7~!#gw~!#gwN!#gc9f2!#g[%2Q1Pf2!#gX%2!zI>1!s4?!vf6!#?[i!#ec~!#ecN!#eO9f4!#eL%!vf$4!#eI%!vf\S32Q!s%+!vr5!#?#i!#cW~!#cWN!#cC9f5!#c@%!vr$5!#c=%!vr^3Q33!#>K~!#>K|!#aK~!#aKN!#a79f1!#a4%!wp$1!#a1%!#3Ln!#=oi!#_<~!#_<N!#_$9f3!#^}%!vf$3!#^z%!{X^4Q!s%,2Q32!#W<~!#W<55!#W,+JS35Q2X!#<w$5!#<w~!#<w5f9!$5b$!#<z~!#<zG!#|M2!ue6!#;vef;!sl$!#;y~!#;yH!#y=336Q!s%+1!#:uvf<!sl$!#:x~!#:xH!#v0337Q37!#9t~!#9txf8!sl$!#9w~!#9wH!#r{2!ue6!#8sef:!sl$!#8v~!#8vH!#ok338Q!s%,6Q36!#7r~!#7r+N!#h0,4Q!#oS%4!s+$5!s+$6S39Q2W!#8#$9!#ghPf2!$9]96!#;9=0Q2^Q!$,f-!$#r~!$#r$2jQ!#t2~!#t23!#<9,g00Ff!vq,!$u0%f1!~Lb!$Gf&2GQ!$rQ09!$Oq00!$%c$!$rQ'ZO2O!$r47!{X20!{X50!{X80!#AP2Uf:Q1R!$#]&!$qX-Q2Wf:f8f7!yG'!sF-!$?~@!x-<0!#71~!#71/8!wc=7!#4J=>!#F?/Xf@f8!$59+!$Ls/>!$Ls-!$w_12f:!$Lp->!$Lp$Q!#]t3Q2YfA!#kU%!$Tw4!$U|%!x,3!$%75Af;f:f9!$Lf5?!sj9!#^<~!#^<e!vD&Ef9Q1^f8!%$C&!zT%!sC&_Q1`f7f3O2O1!$%I/9!$K223f2O4S3:Q1gO3Q1z!$%c'9Q!$hS'3:!s\31!$Kh-!$&-N!#;}12^!s%-nQ2n!#4w~O2Q!$|@$8!%,X$1DU!s1$6!$U/%!s=&0i\!s='b!s=/k;!s='Y!s=/oo!s='Q!t&/F:!s=%g01G^!s?/I@!sV'!#:;$?!sC&!%'L39Q1A!$;Y$!s=1O3ei2Q2x6pB012QO5i2R2x5!s4$RO5i2S2x4!s4$SO5i2T2x!#7d$TO5i2U2x2!s4$UO5i2V2x1!s4$VO5i2W2x0!s4$WO!st%>O5i2X2fk!s4$Xo").
Qed.
#[export] Hint Rewrite ranges_apart_pcB_eqf : bceq.
Lemma prune1pcB_eqf : forall fk, prune1pcB (mkbc fk) = prune1pc fk.
Proof. ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "#$#np%1p%2p'2g0000S10g000PS11O1g001mS12g011QS13g0166S14g01QcS15g002oS16Q11Q!s^$>TS17!s^$4hg00:<S18g004JS19Q19O2O1S1:Q18!s%$0Q11O!s`%3=fS1;O1O2S1<!s@$7!s3%=i203br2pB1120S1>i215hints!s8$1S1?i221K!s4$2S1@i232wv!s5$3S1Ai241w!s4$4S1Bi252wa!s5$5g066bS1Cg006hS1Df0O!ui$68BS1Ef0O1Q13Q12Q14Q1BQ1CQ1Df1O1f0O2Q1Ef!s/&4!sI$5Q1A!sI&2O1!sB$3Q1Ef2!s1'5!sM$6Q1@!sM&3O1!sD&4Q1Ef3!s3,6!sQ$1Q1?!sQ&4O1!sF+5Q1Ef4!s5/1!sU$!vP%Q1>!sZ&5O1!sM-6Q1Ef5!s71!sX'2Q1:Q1=!s^&6O1!sO07Q1Ef6!s93:g009^S1F!vA$6Q19!s+$:!s2-7i262n!w~%6i272k!s2%7i282b!s2%8!xD%i292n1!s2$9i2:2k!s2%:i2;2b!s2%;i2<2sp!s2$<S1Gg065>S1Hf!u9$Gg00=XS1I!u>$1Q1=f3!w`$=f2Q17Q1=g030dS1Jf1g03d:S1Kf!z+&Lg05bdS1MQ1Df=O1f<f;f:f9f8f7O7S1N!sg%f5f<Q!s\%g03eUS1O!s2&LXS1Pf:O1f6f1f0Q1Pf3O1O8g00\dS1QQ!{7,Q1Q!{\-Q1!sg$0\DS1RQ11f8g00]DS1S!sH$O3S1TQ1S!sM$O4f7O4S1U!uE'1n0S1VQ1Vg05g=S1Wf:g044PS1Xg05g]S1YO1O2Q1Wf3Q1XQ!s5%S1ZO2Q1Jf9f2O2O2S1[Q!sz'!uX-Q!uS%Q!uN'Q1Kg03OPS1\!{]%S1]O1S1^Q1OQ!s1%_!un+!sw$0!sz&7Q!uwCQ!ue&!u`,S1`!s3$7!s3%a!sq&1!sqF!ve$:Q!v`-b!s;$;g05h<S1cf=Q1Pf<O1Q1\f3f!uy$dQ1Pf5O1O4!tR+3O4!}B%!t@1`f0O4S1ei2=1bn0112=00020000i2>2hsn101121!s;%2112=12>S1fi2?5apart!s[$?!s[&1n010!s#$!s4Di2@1ai2A2kbi2B2kk!so$@00012112A12B!{W&1!vM%Q1Jf1Q1Kf:!xf%gQ!{H%<O1!{F,f6O7S1h!w#&4f;!sW&Q1O!s,%Pf9!~n$1f0f2O8S1i!wKK7!wK,!{&-6O4S1j!sY%!{,$69_S1k!tg&!tL9!tJ%7S1l!tvDQ1^Q1_f2O8Q!t4&!sW$6Q!y[U9!y[/m!y[%Q1cf<Q1P!|&%df4!yH7e!y-1!y$:n!xw1S1o!tgK!#9F%!|;,pf8O4S1qi2C1xi2D2k0i2E1l!tH%C!t1$12012D12E!z0B!yi9!#6B%Q1LQ!#5e5!#334!wK$3!~h5!wKOb!w9,!}i,df5!w9]r!w93s!uuE!|A$:O1!|='f5f4O7S1tQ1t!sD&;O1!|],f5O7!sA$h!vYX!{R$!vW-!|2&;@S1u!#:=&2!sb9!s`&S1vQ1s!v~3pf9O4S1w!y%m!#3l'gQ!#3F&Q1iQ!~:1<aS1x!~:IyQ1oQ1q!tofi2F2w'i2G1vi2H3leni2I2bki2J2loi2K2hii2L1ei2M1mi2N1ni2O2a1i2P2a2i2Q1c!s|$2000:3112@12F12G2!s1%H!s9&H12I2012J12K2012L12M3!s-%!s9'@12N4012O12912P126!sb,Q!su'!#@>8Q1Lg05dCS1zf=!#?y2{!sJ'Hf=!yb@!#=&&9!#={'Q!#>/,!sfA!}}%!sh1f!#:]LS1|!wpCS1}!yd6z!ud/!#:?$~!t~,<!#:BB9S20!zE2>AS21!u^%!z@<!t0G!#9T'9!t/$!#7i222!{#i!#3@5{!wwMf3!wr&!#5E223!wVD24Q1z!#4{-f4O7S25Q25Q1z!w\/f5O7S26!s?$~!u#[!#4b%9S27!#5G1?_S28f2f=!#5B?Q23Q!#5&gS29!zG6!z4'!yf4A=S2:!yfC!x|kS2;!#4<~!#4<2S2<O3pB012=Q!#OD%4Q15Q!#U:&!#9G%=!#T'$!#S{$!#Sr$!#Sj$!#Sa$!#Ne%2=Q1zf7O1Q2=Q!#N[=Q1Lf5!#5;/6S2>Q!#3HD!w|4f4!#3B/6S2?!x48Q1l!whLS2@!}iU2>Q!}#Ef2!|y06S2AQ2Af3!|v06Q2AQ2?!t18!uQ&!|M0Q1v!|#LS2B!w%TQ!vq<y!{[l!#<n~!#<n32<O3i2R1p!{]$R!{]$!#Wl'!s/+!#Ev$!{?$H!s+$B!s+$Ai2S2wn!s2$Si2T2wk!s2$Ti2U2wb!s2$US2CQ2:!{o%C!{o3!#;J6~Q!z2ES2DQ24Q!#7D$!#71?!xSW!#5T9f4!#5L>6!#5LmE!xr~!xr9!xm$E!xm$9Q2C!x%$QS2!s5%8f0f8O2!sJ$QQ2F!x45!wUL!}k7f5!#IN@7!#;2kQ!#9F~!#9F4!vx22CQ21!{o<2E!va629!u%~!u%Bg00Ff!ts,2!x>3!|6-!#ErC!#Gp,j!sZ'V!s%$Wf9!#`0+Q!#`0&8!#`0$!sT-!#ErD!t21!#XMY!#X;8Q!#^b<!#T,F!sI$!#^6U!#4ZD!#]}%9O1O2S2GQ26!vN,;f:!sB&Q1O!s,%Pf8O1f4!#JL+H!#YoJ6!#]h75O4S2I!#;L+21!wj%!tB5!#K03!tl=!#K0,!t&&!x+$5!x7QT!x7,;!#3U%!#]L_!x21S2J!#Ve47O4S2K!#Lsu!|xK!#Ls-!{is!#\k\!vX3L!uuEz!#DI-f3O7S2MQ2MQ25!s+$6!#49^!v=/!zs%8f2!#L?>3O8Q2L!#R=o!}v'!}h/2HQ!|Y0:!|YC2JQ!z+h!#9U~!#9U2O2Q!#ig$7!#ye%BZ!s1$6Q!#`r$!s='D?!s='x!s=/Ed!s='M!s=/GH!s=%g063W!s?/Hk!sV'!#<\$C!sC&!#wz18Q1E!z+,!s;'O3ei2V2x5pB012VO5i2W2x4!s4$WO5i2X2x!#;q$XO5i2Y2x!#AX$YO5i2Z2x1!s4$ZO5i2[2x0!s4$[O!st%CO5i2\2fk!s4$\o").
Qed.
#[export] Hint Rewrite prune1pcB_eqf : bceq.
Lemma prunepcB_eqf : forall fk, prunepcB (mkbc fk) = prunepc fk.
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "##H\p%1p'2g0000S10g000PS11O1g001mS12g011QS13g0166S14g01QcS15g002oS16Q10Q11O1Q!sc$>TS17!s3':<S18Q16g004hS19Q18g004JS1:Q1:O2S1;O1S1<O2S1=O1S1>Q18!s%$!sy-3=fS1?O1O2S1@!s@$7!s3%Ai205cachepB1120S1Bi215hints!s8$1S1Ci222kn!s5$2S1Di232wv!s5$3S1Ei241w!s4$4S1Fi252wa!s5$5g06JVS1Gg006hS1Hf0O!v2$6L5S1If0O1Q13Q12Q14Q1FQ1GQ1Hf1O1f0O2Q1If!s/&4!sI$5Q1E!sI&2O1!sB$3Q1If2!s1'5!sM$6Q1D!sM&3O1!sD&4Q1If3!s3,6!sQ$!v>'C!sV&4O1!sK+5Q1If4!s5/!sT%g03CgQ11!s6,0=XS1J!sl,6O1f5!sa&0O6Q1If6!s7/O3pB0122!tQ'!xW$B!sc&5O1!tD'g00]DS1K!t5$!sn%!sl'1Q!s=-!si'2Q1>Q1A!tT5!sS'f0O7!t\0!s?1>g00FfS1L!sk$If7!sO'!sM+1f0O8O2i262x0!u;$6O5i271x!s3$7O5!v7-Q!v2/7O1!tE+!v2&7!s7/O3!v+88O1!sN'g00\DS1MQ1!xB$O3S1N!so%8!sI'Q!s8%!v-99O1!sP'Q!sl%3f2O3S1O!v5'9!sF,O!v0,9^S1P!u?$If:!sJ+3O6!s:$J!t/$8Q1<!t;'9!ys$!s8&O2S1Qg06MQS1Rf5O1!sF$<Q!s;$NkS1S!y%$2S1Tg00\dS1U!s_%f0f3O4S1VQ!s8'g00QmS1WQ1Hf<!|0%S1X!uA$=!sK$6Q1<f0Q1XO4f2O3O4i281rn10112700021012800!sx/>2Q!#3C$Yf1O4S1Zi292kb!s[/112900S1[!uK$!#3A'Q1Ag066bS1\Q1Hf=O1f<f;!v@$7f4f1O!#401Q1?!s[$f1!sn4f6f2f4O2!sW=U!sW0U!sL3g03ihS1]Q11f5f1O3Q1]Q1?f4f0O3!v+$4i2:1pi2;4scs2n200112:00012012812;S1^i2<3h!sD+7!sD':12<i2=4kepti2>4scs1!sh0112=12>i2?3h!sA+7!sA':12?i2@3br2i2A6cache'!sK3@12!y]8QQ!yM2Q1TQ!y'1_ES1_f<!x~%`!x~6`!x~'!xy7Z!xY5!xV78BS1af=!xQ\Q1IfAf@f?f>f=f:!x^$8Q1^!w27!vz7S1b!vv7S1c!vh7S1d!#6b%:Q1PQ13Q14Q15!v1$1!td,<Q1ApB112@!#;-$i2B1K!s1$B!#:y$!#:q$!#:h$i2C2sp!s2$CS1eQ1af:O1Q1e!~b7!|:5f2!vZ27Q!uI9!y09!uF16Q1<i2D1!#=H$DS1fQ1_!t]%f!#4A<!ybCf1!#<~$!yW2!s=%!yZTc!u?<i2E1o!uD$EQ!#9b%!t{:4!t{0S!#>L&!#5y+2O4!s5+Q1_f;!{l%g!{l6gO4f1!u8;!si+Yf0!sH1!{y:Q1a!x>+8f6f3!{tT!{r'<f9!{tT!yNKO2Q!#8~$:!#BT$0h6!s1$6Q!#7[$!s=&6PI!s='G!s=&!#;--f2O6!yl'!sF3!#<8%4f3O3S1h!#>_$!#;p/Q!s<'O3e!#>p&!#>k&i2F2IH!s4$Fi2G4rest!s4$G!s+$Bf0!sR&2!s-&3!s-&4!s-&5!s-&CO5i2H2fk!s4$Ho").
Qed.
#[export] Hint Rewrite prunepcB_eqf : bceq.

#[export] Hint Rewrite zf_coversB_eqf kentry_overlayB_eqf kentry_readableB_eqf kn_readableB_eqf kn_overlayB_eqf : bceq.

Lemma filter_nil_app : forall (l1 l2 : list kentry),
  List.filter is_factb l1 = [] -> List.filter is_factb l2 = [] -> List.filter is_factb (l1 ++ l2) = [].
Proof. intros l1 l2 H1 H2. rewrite List.filter_app, H1, H2. reflexivity. Qed.
Lemma filter_if_single : forall (c : bool) K,
  is_factb K = false -> List.filter is_factb (if c then [K] else []) = [].
Proof. intros c K H. destruct c; cbn; rewrite ?H; reflexivity. Qed.

Lemma kcut_nofacts : forall mk kn wb wk wn kb kk len,
  (forall a n, is_factb (mk a n) = false) ->
  List.filter is_factb (kcut mk kn wb wk wn kb kk len) = [].
Proof.
  intros mk kn wb wk wn kb kk len H. unfold kcut.
  apply filter_nil_app.
  - apply filter_if_single. apply H.
  - match goal with |- List.filter is_factb (if ?c then _ else _) = [] => destruct c; [|reflexivity] end.
    destruct (split_lit (mkAlu ALU_ADD (mkAlu ALU_ADD wb (ELit wk)) wn)) as [hb ho].
    cbn [List.filter]. rewrite H. reflexivity.
Qed.
Lemma ktrim_nofacts : forall mk kb kk l0 k w,
  (forall a n, is_factb (mk a n) = false) ->
  List.filter is_factb (ktrim mk kb kk l0 k w) = [].
Proof. intros. unfold ktrim. apply filter_nil_app; apply filter_if_single; apply H. Qed.
Lemma kword_cut_nofacts : forall kb kk w' v k w, List.filter is_factb (kword_cut kb kk w' v k w) = [].
Proof.
  intros. unfold kword_cut. destruct v; try reflexivity.
  apply filter_nil_app; apply filter_if_single; reflexivity.
Qed.
Lemma prune_zf_nofacts : forall mk allkn wb k w K kb kk len apart hints diffbase,
  (forall a n, is_factb (mk a n) = false) -> is_factb K = false ->
  List.filter is_factb (fst (fst (diffbase tt))) = [] ->
  List.filter is_factb (fst (fst (prune_zf mk allkn wb k w K kb kk len apart hints diffbase))) = [].
Proof.
  intros mk allkn wb k w K kb kk len apart hints diffbase Hm HK Hd. unfold prune_zf.
  destruct (expr_eqb kb wb).
  - destruct len; cbn [fst]; try (apply ktrim_nofacts; exact Hm);
      (destruct (Z.leb (k + Z.of_nat w) kk); cbn [fst List.filter]; [rewrite HK; reflexivity | apply kcut_nofacts; exact Hm]).
  - destruct (apart tt); cbn [fst List.filter]; [rewrite HK; reflexivity|].
    destruct (kcut mk allkn wb k (elen w) kb kk len) as [|c cs] eqn:E; [exact Hd|].
    cbn [fst]. rewrite <- E. apply kcut_nofacts. exact Hm.
Qed.

Ltac nfcrush :=
  cbn [fst List.filter is_factb];
  first [ reflexivity
        | apply kword_cut_nofacts
        | (apply filter_nil_app; apply filter_if_single; reflexivity)
        | match goal with
          | |- context [if ?c then _ else _] => destruct c; nfcrush
          | |- context [match ?h with nil => _ | cons _ _ => _ end] => destruct h; nfcrush
          | |- context [match ?h with ELit _ => _ | _ => _ end] => destruct h; nfcrush
          | |- context [match ?h with Z0 => _ | _ => _ end] => destruct h; nfcrush
          end ].

Lemma prune1p_facts : forall allkn sp wa w wv K hints,
  List.filter is_factb (fst (fst (prune1p allkn sp wa w wv K hints))) = List.filter is_factb [K].
Proof.
  intros allkn sp wa w wv K hints. unfold prune1p.
  destruct K as [[kb kk] w' v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|[kb kk] n|a1 n1 a2 n2|[kb kk] len c|[kb kk] len]; cbn [List.filter is_factb];
    try reflexivity;
    try (apply prune_zf_nofacts; [reflexivity|reflexivity|]); nfcrush.
Qed.

Lemma prune1pc_facts : forall allkn sp wa w wv K hints br2,
  List.filter is_factb (fst (fst (prune1pc allkn sp wa w wv K hints br2))) = List.filter is_factb [K].
Proof.
  intros allkn sp wa w wv K hints br2. unfold prune1pc.
  destruct K as [[kb kk] w' v|[kb kk] len|[kb kk] len bk|lo hi|e m|e lo hi|[kb kk] n|a1 n1 a2 n2|[kb kk] len c|[kb kk] len];
    try apply prune1p_facts.
  - destruct (expr_eqb kb (a_base wa)); [apply prune1p_facts|]. nfcrush.
  - destruct (expr_eqb kb (a_base wa)); [apply prune1p_facts|].
    unfold kzero_cut. destruct (ranges_apart_pc _ _ _ _ _ _ _ _ _); [reflexivity|].
    destruct (kcut KZero allkn (a_base wa) (a_off wa) (elen w) kb kk len) eqn:E; [nfcrush|].
    cbn [fst]. rewrite <- E. apply kcut_nofacts. reflexivity.
  - destruct (expr_eqb kb (a_base wa)); [apply prune1p_facts|]. nfcrush.
  - destruct (expr_eqb kb (a_base wa)); [apply prune1p_facts|].
    unfold kfill_cut. destruct (ranges_apart_pc _ _ _ _ _ _ _ _ _); [reflexivity|].
    destruct (kcut (fun a n => KFill a n c) allkn (a_base wa) (a_off wa) (elen w) kb kk len) eqn:E; [nfcrush|].
    cbn [fst]. rewrite <- E. apply kcut_nofacts. reflexivity.
  - destruct (expr_eqb kb (a_base wa)); [apply prune1p_facts|].
    unfold kunk_cut. destruct (ranges_apart_pc _ _ _ _ _ _ _ _ _); [reflexivity|].
    destruct (kcut KUnk allkn (a_base wa) (a_off wa) (elen w) kb kk len) eqn:E; [nfcrush|].
    cbn [fst]. rewrite <- E. apply kcut_nofacts. reflexivity.
Qed.

Lemma prunepc_facts : forall allkn sp wa w wv kn hints cache,
  List.filter is_factb (fst (fst (prunepc allkn sp wa w wv kn hints cache))) = List.filter is_factb kn.
Proof.
  intros allkn sp wa w wv kn. induction kn as [|K rest IH]; intros hints cache; [reflexivity|].
  cbn [prunepc].
  destruct (match kbase K with Some kb => match br_lookup cache kb with Some r => (r, cache) | None => (base_range allkn kb, (kb, base_range allkn kb) :: cache) end | None => (None, cache) end) as [br2 cache'].
  destruct (prune1pc allkn sp wa w wv K hints br2) as [[kept scs1] hs1] eqn:E1.
  destruct (prunepc allkn sp wa w wv rest hs1 cache') as [[r scs2] hs2] eqn:E2.
  cbn [fst]. rewrite List.filter_app. pose proof (prune1pc_facts allkn sp wa w wv K hints br2) as H1. rewrite E1 in H1. cbn [fst] in H1.
  rewrite H1. specialize (IH hs1 cache'). rewrite E2 in IH. cbn [fst] in IH. rewrite IH. cbn [List.filter]. destruct (is_factb K); reflexivity.
Qed.

Lemma carry_facts : forall log kn hints,
  List.filter is_factb (fst (fst (carry log kn hints))) = List.filter is_factb kn.
Proof.
  intros log kn hints. induction log as [|[a w v] older IH]; [reflexivity|].
  cbn [carry]. destruct (carry older kn hints) as [[kn1 scs1] hs1]. cbn [fst] in IH.
  destruct (prunepc _ _ _ _ _ kn1 hs1 []) as [[kn2 scs2] hs2] eqn:E.
  cbn [fst List.filter is_factb]. pose proof (prunepc_facts (facts_of kn1) (mk_sprep (facts_of kn1) (a_base a) (a_off a) (elen w)) a w v kn1 hs1 []) as H.
  rewrite E in H. cbn [fst] in H. rewrite H. exact IH.
Qed.

Fixpoint carryB (bc : bctx) (log : list sentry) (kn : list kentry) (hints : list bool)
  : list kentry * list sidecond * list bool :=
  match log with
  | [] => (kn, [], hints)
  | SE a w v :: older =>
      let '(kn1, scs1, hs1) := carryB bc older kn hints in
      let '(kn2, scs2, hs2) := prunepcB bc (mk_sprepB bc (a_base a) (a_off a) (elen w)) a w v kn1 hs1 [] in
      (KWord a w v :: kn2, scs1 ++ scs2, hs2)
  end.
Lemma carryB_eq : forall log kn hints, carryB (mkbc (facts_of kn)) log kn hints = carry log kn hints.
Proof.
  intros log kn hints. induction log as [|[a w v] older IH]; [reflexivity|].
  cbn [carryB carry]. rewrite IH.
  pose proof (carry_facts older kn hints) as HF.
  destruct (carry older kn hints) as [[kn1 scs1] hs1]. cbn [fst] in HF.
  rewrite !facts_of_filter, <- HF, <- !facts_of_filter.
  autorewrite with bceq. reflexivity.
Qed.

Lemma p_aluop_eqb_refl : forall a, aluop_eqb a a = true. Proof. intros []; reflexivity. Qed.
Lemma p_mulop_eqb_refl : forall a, mulop_eqb a a = true. Proof. intros []; reflexivity. Qed.
Lemma p_expr_eqb_refl : forall x, expr_eqb x x = true.
Proof.
  induction x; cbn -[Z.eqb Nat.eqb]; rewrite ?p_aluop_eqb_refl, ?p_mulop_eqb_refl, ?IHx, ?IHx1, ?IHx2, ?Z.eqb_refl, ?Nat.eqb_refl, ?Bool.eqb_reflx; reflexivity.
Qed.
Lemma p_prune1pc_eq : forall allkn sp wa w wv K hints br2,
  match kbase K with Some kb => br2 = base_range allkn kb | None => True end ->
  prune1pc allkn sp wa w wv K hints br2 = prune1p allkn sp wa w wv K hints.
Proof.
  intros allkn sp wa w wv K hints br2 Hb.
  destruct K as [[kb kk] w' v|[kb kk] len|[kb kk] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[kb kk] len fc|[kb kk] len];
    cbn [kbase] in Hb; try reflexivity; subst br2; unfold prune1pc, prune1p, prune_zf, kzero_cut, kfill_cut, kunk_cut;
    destruct (expr_eqb kb (a_base wa)); reflexivity.
Qed.
Definition p_br_cache_ok (allkn : list kentry) (c : list (expr * option (Z * Z))) : Prop :=
  Forall (fun p => snd p = base_range allkn (fst p)) c.
Lemma p_br_lookup_ok : forall allkn c b r, p_br_cache_ok allkn c -> br_lookup c b = Some r -> r = base_range allkn b.
Proof.
  intros allkn c b r Hc. induction c as [|[b' r'] rest IH]; cbn; [discriminate|].
  apply Forall_cons_iff in Hc as [H1 Hc]. cbn in H1.
  destruct (expr_eqb b b') eqn:E.
  - intros H. injection H as <-. apply p_expr_eqb_eq in E. subst b'. exact H1.
  - apply IH. exact Hc.
Qed.
Lemma p_prunepc_eq : forall allkn sp wa w wv kn hints cache,
  p_br_cache_ok allkn cache ->
  prunepc allkn sp wa w wv kn hints cache = prunep allkn sp wa w wv kn hints.
Proof.
  intros allkn sp wa w wv kn. induction kn as [|K rest IH]; intros hints cache Hc; [reflexivity|].
  cbn [prunepc prunep].
  destruct (kbase K) as [kb|] eqn:HK.
  - destruct (br_lookup cache kb) as [r|] eqn:HL.
    + rewrite (p_prune1pc_eq allkn sp wa w wv K hints r) by (rewrite HK; exact (p_br_lookup_ok _ _ _ _ Hc HL)).
      destruct (prune1p allkn sp wa w wv K hints) as [[kept scs1] hs1]. rewrite (IH hs1 cache Hc). reflexivity.
    + rewrite (p_prune1pc_eq allkn sp wa w wv K hints (base_range allkn kb)) by (rewrite HK; reflexivity).
      destruct (prune1p allkn sp wa w wv K hints) as [[kept scs1] hs1].
      rewrite (IH hs1 ((kb, base_range allkn kb) :: cache)) by (constructor; [reflexivity | exact Hc]). reflexivity.
  - rewrite (p_prune1pc_eq allkn sp wa w wv K hints None) by (rewrite HK; exact I).
    destruct (prune1p allkn sp wa w wv K hints) as [[kept scs1] hs1]. rewrite (IH hs1 cache Hc). reflexivity.
Qed.

Definition g1 (fk : list kentry) (sp : sprep) (wa : saddr) (w : nat) (wv : expr) (K : kentry) : list kentry :=
  fst (fst (prune1p fk sp wa w wv K [])).

Ltac pk_crush :=
  cbn [fst snd];
  first [ reflexivity
        | match goal with
          | |- context [if ?c then _ else _] => destruct c; pk_crush
          | |- context [match ?h with ELit _ => _ | _ => _ end] => destruct h; pk_crush
          | |- context [match ?h with Z0 => _ | _ => _ end] => destruct h; pk_crush
          | |- context [match ?h with nil => _ | cons _ _ => _ end] => destruct h; pk_crush
          end ].

Lemma prune1p_nil : forall fk sp wa w wv K,
  prune1p fk sp wa w wv K [] = (g1 fk sp wa w wv K, [], []).
Proof.
  intros. unfold g1, prune1p, prune_zf.
  destruct K as [[kb kk] w' v|[kb kk] len|[kb kk] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[kb kk] len fc|[kb kk] len]; pk_crush.
Qed.
Lemma prunep_nil : forall fk sp wa w wv kn,
  prunep fk sp wa w wv kn [] = (flat_map (g1 fk sp wa w wv) kn, [], []).
Proof.
  intros fk sp wa w wv kn. induction kn as [|K rest IH]; [reflexivity|].
  cbn [prunep flat_map]. rewrite prune1p_nil, IH. reflexivity.
Qed.

Inductive pk_res := PKeep | PRepl (l : list kentry).
Definition pk_list (K : kentry) (r : pk_res) : list kentry := match r with PKeep => [K] | PRepl l => l end.

Definition prune1pcK (bc : bctx) (sp : sprep) (wa : saddr) (w : nat) (wv : expr) (K : kentry) (same : bool)
  (br2 : option (Z * Z)) : pk_res :=
  let k := a_off wa in
  let wb := a_base wa in
  let zfK (mk : saddr -> expr -> kentry) (kb : expr) (kk : Z) (len : expr) :=
    if same then
      match len with
      | ELit l0 => PRepl (ktrim mk kb kk l0 k w)
      | _ => if Z.leb (k + Z.of_nat w) kk then PKeep else PRepl (kcutB bc mk wb k (elen w) kb kk len)
      end
    else if ranges_apart_pcB bc sp wb k (elen w) br2 kb kk len then PKeep
    else match kcutB bc mk wb k (elen w) kb kk len with
         | [] => if ranges_apart_pcB bc sp wb k (elen w) br2 kb kk len then PKeep else PRepl []
         | cut => PRepl cut
         end in
  match K with
  | KAlign _ _ | KRange _ _ _ | KWr _ _ | KDisj _ _ _ _ => PKeep
  | KImg lo hi =>
      match wb with
      | ELit 0 =>
          let r1 := if Z.ltb lo (Z.min k hi) then [KImg lo (Z.min k hi)] else [] in
          let lo2 := Z.max lo (k + Z.of_nat w) in
          let r2 := if Z.ltb lo2 hi then [KImg lo2 hi] else [] in
          PRepl (r1 ++ r2)
      | _ => if Z.ltb (hi - lo) (2 ^ 64) then
               (if ranges_apart_pB bc sp wb k (elen w) (ELit 0) lo (ELit (hi - lo)) then PKeep else PRepl [])
             else PRepl []
      end
  | KZero (SA kb kk) len => zfK KZero kb kk len
  | KFill (SA kb kk) len c => zfK (fun a n => KFill a n c) kb kk len
  | KUnk (SA kb kk) len => zfK KUnk kb kk len
  | KWord (SA kb kk) w' v =>
      if same then (if (Z.leb (kk + Z.of_nat w') k || Z.leb (k + Z.of_nat w) kk)%bool then PKeep else PRepl (kword_cut kb kk w' v k w))
      else if ranges_apart_pcB bc sp wb k (elen w) br2 kb kk (elen w') then PKeep
      else if (Nat.eqb w 1 && Nat.eqb w' 1 && expr_eqb wv v)%bool then PKeep
      else if ranges_apart_pcB bc sp wb k (elen w) br2 kb kk (elen w') then PKeep else PRepl []
  | KBlob (SA kb kk) len bk =>
      if same then
        match len with
        | ELit l0 => let l := (l0 mod 2 ^ 64)%Z in
                     if (Z.leb (kk + l) k || Z.leb (k + Z.of_nat w) kk)%bool then PKeep else PRepl []
        | _ => if Z.leb (k + Z.of_nat w) kk then PKeep else PRepl []
        end
      else if ranges_apart_pcB bc sp wb k (elen w) br2 kb kk len then PKeep else PRepl []
  end.

Lemma prune1pcK_eq : forall fk sp wa w wv K br2 same,
  (match kbase K with Some kb => same = expr_eqb kb (a_base wa) | None => True end) ->
  pk_list K (prune1pcK (mkbc fk) sp wa w wv K same br2) = fst (fst (prune1pc fk sp wa w wv K [] br2)).
Proof.
  ltac2:(KReplay.run1z (kr_t_AxSymExec3B ()) [] "#27Vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g0000S10g000PS11O1g011QS12g0166S13g01QcS14g002oS15Q11g004hS16g00:<S17g004JS18Q18O2O1S19g00>TS1:Q16Q15p-0g06MQS1;f2O1g00=XS1<Q1:f1g030dS1=f0g03d:S1>f6O1O2O3g06QmS1?i201xi212kbn10112000021012100Q11!t2+Q1;f0O1Q!t$%3Q1=f0Q1>f8!sv%Q1?!sf7<Q10Q!uo%6RIS1@f1g06SgS1Ag006hS1Bf:O1f9f8f7f6f1f3f4O8O2g025AS1C!sf'Q10g03=fS1DO1Q1CQ17!sA-Q1DO1O2S1E!s3$:!t>$8BS1Ff:!t&,g00]DS1G!sG$!t5$3O3O3i221HpB1122f3Q1!s%%4Q15!ur/g06UGS1Hf2f1f0O3!v$+9!v$+>!v$%S1I!v'CQ1@Q1Hf3f2f1O3S1JQ1AQ1Bf@O1f?f>f=f<Q1Jf9f:O8O2Q!u|0Q!uw+!ub+Q1Ff@!s_-Q!uY':!uY'!uT%i231v!s1$3i241w!s1$4f0!ua$8!uj5Q1Hg03OPS1Kf3f2O2S1L!ut2<!ut+A!ut'M!ut8g009^S1NQ1:Q1=f4!sY+S1O!s:$!v;2Q1Kf5f4O2S1P!tK$3S1Q!vE&DO1fCfBfAf@Q1Qf0f>!vELD!s_-!vE+>!xx,54samepB0125Q1NQ12!v;'5Q19!s2-:i262n2!va$6i272k!s2%7i282b!s2%8S1Ri293br!s6%9i2:2n1!s2$:i2;2k!s2%;i2<2b!s2%<i2=2sp!s2$=S1Sg065>S1TfCO1Q1S!vF3QQ1:g06VdS1UQ1=f5Q1>fB!vv%V!vv$Ug00TjS1Wg00?4S1Xg00?oS1Yf4g03GDS1Zf3O1O2g03eUS1[!se%Q1XQ1YQ!s5%Q1Z!ws'\!wZ%]O2S1^g06XCS1_g06YbS1`g05e_S1af5f4f3f2!se&fAO6S1bO1n010!s#$!y1$S1c!tp%f0fC!u-&!sX&g03LXS1dfAO1f>f5f4Q1d!tu$8S1eQ1_!uQ'1n0S1fQ1fg05g=S1gfAg044PS1hg05g]S1i!uD%gf3Q1hQ!s5%O2Q1=f@f2O!{;$j!sw+Q!t'&`!y2$1O1O1S1k!u,1!s4B125!s4&1!zRH:Q17!s7-O2S1lQ!x&&!s//^g00\dS1m!sd0m!t,3g00\DS1nQ11!{I'1O1O3!s0$DO1O4!{]'O4S1oQ!svCQ1b!sa7!x83p!tu%g014SS1qfD!x@3Q!x;&!x9/Q1o!uT'j!s2-!sd=Q1>Q1PO1S1rQ1[!s1&s!sv1!uFD!v0%!v-9ti2>5apart!x8$>!xT81!s4<101!u;'T!uy=!{609S1u!u~:!si?Q1rQ!up,9!s\$!u&\!#5S&?1bpB012?Q!#7:%!#7=86f5O2S1vf4f3O3S1w!}|'!|R'W!#3C$f5Q1Zf4!}6%[fC!#3]0CO1Q1Z!#4Z&x!sz%yO2S1z!}9'af6!#3P$!sV&fBO6S1{O1S1|!z?1!tH'TfEfDQ1>!t+%!t3&dfBO1f?f6f5Q1d!t_$9S1}!~S-f!s%$gfB!#3%+Q1gf4!#382Af3!#38$~!sc-!so%!#3'~!y#%!v~&!s-+Q1z!{TF!~g%w!~g,S20!{b821!stF{!sa92!wT6!~#$!wT<!wR-8S23Q2!|G+~!s2,!s>&!}Bd}!t,9!s>&!|Ebf0Q1^!|<>7f6O2S24f5f4O3S25!|<,!{L'7!{N%Q1[!#@i$O6S26!#;t2!y>P!y,I25!y,/7!xJ98!stE26!#8qD!vK'g00FfS29!sk+2!uP$!vW1wQ1_!ufG2!wJ&eS2:Q!sz-1{!sz8|!szH2!sz&!y,$?01!x[%pB212?!#B]5c!w_Hp!s{&Q1u!yB8!y,2!#4E0C!#4E05!#4E2Bf4O2O2S2;!sc+!sn&!#4D1S2<!#4G>!yyO28!}[';!s2+!s=&!|_N!|Q+2:Q1~!|T>8f7O2S2=f6f5O3S2>Q2<!{xw>!{x,!{:7!uS%!vQ/!u7+!{8-7!z<425!{8K!#KP%e!{50!ta&2S!z@425Q1k!v#HtO3O3S2@!{@J!#=k%Q!#;1%k!y@Z!#6o&!vU8!|qK!tW%u!|$-!#I$-u!#<nR!u3N!#By:u!#BOR!ugN!{V$4f3O2S2A!#Ux%2B!ud'O!s/'!#BC&3Q1Zf2!#BC&A!#BC0AO1Q1Zf@!yS%C!#@M%2D!#9r+4!#W+$!sS&f@O6S2E!#9r2!tB'TfCfB!#Th%!t,+df@O1f=!#C-$d!tY$9S2F!#4v5@!#4v02!#4v2?f!s1$S2G!sc,!so&!#B=]S2H!x^LO!s/32D!#3AKB!#3A@S2I!#<8EE!#<8DS2J!tt'q!wV=!wT-8S2KQ2I!uH'G!s2-!s>%!#B?b2F!t,:F!t,a!#;z'!|/,!x:Y!vP+!v#;!vh>Q1>Q2AO1S2LQ1[!s1&M!vz+!v_~l!}#AQ2LQ!tW,9!w1hg063WS2NQ1BfCO1O1S2Og06HkS2P!s7$6!#9v2B!#_z%CO1!#_?$f?!s;$Of=!#_{KC!s`0!#_{%=!#_{&ef<f0O6pB0122!s+$3i2@2w'!s2$@i2A2kk!s2$A!s+$1f1f0O2i2B1si2C6a_basei2D5a_off!v@$B01012112C12Di2E1a!sa$E!#f\&!#g+&!#g%15i[S2Q!t-%O!#d1&7!#d1'<O!#d1$2R!#g#F2Qf2f1O2S2S!vb&>O1f=f<f;f:Q2Sf7f8!vaL>!s_-!va+8!#f}2F1n!s1$F!#fr+!#fo02QQ1K!te'T!u]0:!u]+?!u]'U!u]:!#fc&3!sT+S2!#]^$!uw2Q2Af2O2S2W!ux&BO1!xx%f>Q2Wf0f<!uxLB!s_-!ux+<!ux,!#fP'SQ1T!|W%!#d|22W!ts$U!#ho'!#;~%X!vE$Uf2Q1`g05_JS2YQ2Qf5f4f0!#<$/ZO1S2[!sl'XQ2Cf4O2S2\!#<_$g05VnS2]!|?&!w5$!~:75f4f3O8!#<u:XQ1x!#Pd$^!#=_%!sy%E!sy+!#Sw47f6f5!sy5S2_Q!s%+!t,,Y!#QB%Q1Z!#ZV$S2`!#HP$a!t@0F!t@+!sS$!sZ&d!~l$8f7f6!t@7bQ2bi2G3leni2H2l0i2I2opi2J2sxi2K2loi2L1ei2M2k0i2N1i!}k$G00081012H1012F3012I12E12?!s1D4012J12K12F12L!s4&M12N12F!um%f0fA!xa&Q1[!s,%df?O1f<!#AZ$O8S2c!us$0Q11Q1U!uy&B!uy+!sa5!s_&!vw&!se&!#NR3dQ1`!#?'$!#4'$S2eO1S2fi2O1l!|n-0020!u+$O!sh1!#A#,1!#\>MQ2X!s/-5Q1lf2!#@0EZ!#M-8!so%\!#AdKQQ1P!#Fb$g!#An+S2h!#Aq8i!s~Dg05XJS2jQ2Q!#dc$!|d<S2k!#BCD!uG'^!uGN24f5O2S2l!#D7Bm!w,F!u?$E!~&@S2n!t-9o!yx3pQ!s%+!uN&a!uNO=f6O2!uKCq!uKKF!#35?S2r!t-9s!uK3tQ2t!~v3112F31!~`,!s1C41!~v01!~v/S2u!#Be&qfB!~|;!~z+v!vpLW!viCw!s`%!wo$!vQ$B!tJBx!twE!#D\$!sU%yQ2w!#DZ3!x,Fe!t}9z!#4R-1!#4R7!#Fu81T!vv=!#6t&9S2{Q!v00x!sdG!ue+9S2|!ue8!u,V!#Y8$}!#?4%?Q1N!#DS&1pB1000!s+%S2~!#B<,!s/+!vl%pB112G!s+$A!s+$1i2P2w!#Bv$Pi2Q2wk!s2$Qi2R2wb!s2$Ri2S2m!s>%SS30Q2~Q2jf0fBO!#G8$SS31Q30!#@^:!#@P,!#@+'!#?z&f!#?mB7!#?m9!#?c&f3!#?[A!sg4S32Q!s%+!ss&!#?>%f4!#?6A!ss63Q33!#>_~!#>_$Q2{!#><-f0!#>4A7!s]1!#>4234Q2f!#=sV!z>+OQ!#G{%!#G~3g!tI%!#I[%Uf3Q1`Q!#F1$6f5!#F1$!$&u&35O1S36!t{&1XQ1\f5O2S37!#Co&jQ2Q!#q}$!#y~46f5f4O8S38O1S39!uZ3:!xL2Q2rO1S3;!sN3<Q!s%+1!#EZ0EO1Q1ZfDO1O2S3=f8O2S3>!ti0GQ1>!sN%!sU&dfD!$8`&O8S3?O1S3@!tA3AQ3A!yK~!yK'!#^q@!|o%9S3B!#E/0k!sd&!s>&!yR4C!yRZ1!#jMK!s-'5Q1lf3!#8jD35!#8j73D!sq%Q37!#?WM1vf4O2S3E!#;oA3F!tgF8!sa9G!vr3HQ2t!s%,!u+&>!u+OKf9!z^%If7!#AfC3J!u2F?!sa9K!u23LQ3L!#AA~!v,&!#bN>!#H'&3MQ2i!u@%Q1l!{1'lQ!s>&!#<te!sw'B!t7:B!t7kO!#}v'!#4<&@O1Q1Z!#Wy%3Nf3O2S3!$/Q83E!#6{%4!#6{+7f6!#6{$!$-J&3PO1S3!#oH%f1!#5,&nO1S3R!#<c6f3Q1_Q!#4|4SQ!s%+!sN%4!#5y/HQ1>fF!wz%!s,$dfEO1!$FY$O8S3T!#<C4UQ3U!#5v~!#4<G5Q1lf4!|7FP!|79!$;C%f1Q2mQ!#M,2!sB&3Q3JQ!|a5WQ!s%+!sN%4!~iQ:f9O2S3X!~p%Y!~lA!uXFT!s^7!u'3ZQ3Z!~f~F!{x,5!#`Z41vf0O2S3[!{_&0Q3Q!zD$!s%3!ym~!ymN0Q3V!xAN24f1!#7{B!suN3If3!#8rD\Q!s%+!t%NXf4!t%E]Q3]!wO~!yA'3Q18!$$Y-3PO2!#g,54g00DiS3^f0O1O2Q3Q!x7G3V!#m8%i2T1zpB012Tf0O1S3_Q14!$%x/!x5,g01RBS3`!t8%S3a!vH,S3b!tl43a!$'@I!}yE!$G/7!u8&!u3$Ff0O1g01\kS3c!#PK%!u;71Kf;f:O2S3dg01]W!#nt&S3eO2S3f!uH/g!uH5f!uHlg!uH>i2U4len!#QV$Ui2V4len1!s4$V!s+$I!#p{'!uc@!uZ$a!#qP'S3hO2S3i!uZ/j!uZ5i!uZlj!w|CU!uJ7g01b`S3k!uOCcL!uO,lO2S3m!uO/n!uO5m!uOln!uOXQ!uJEeD!uJ,oO2S3p!uJ/q!uJ5p!uJlq!uJY1:Q14!$]V%!}#:=f<O2S3rg01f_!$/Z$f0O4S3sO2S3t!uX/u!uX5t!uXlu!uXCG!#3Q$!s+$K!s+$J!t},!u`'8!#5v:!uW$h:!uW/vO2S3!$Iw-3x!uW5w!uWlx!uWC!uQ%Ni2W1!#~5$W!u\3n0112L01081112T!#A9hW!#Ly&!#Yb3!#YZ%36!#@|~!#@|a3Q3DQ3FQ2q!s%,3JQ3J!#>B~!#>B$e!#D\4!#DR1`!#oUD1O8S3yO1!#[=G3O8S3zO1S3{Q!s%+!#L{F4O8S3|O1S3}Q3}!#E~~!#E~r3y!|E7!s^Fz!s^7S3~Q!s%+!sjE|!sj840Q40!#E9~!#E9'!#Cu3!yeCQ!#D,%8S41!#Cx7`Q41O1!#5#g41!#5#Cf0O1!#A;7!u>%IQ1>fG!u>%!s,$dfFO1f;f:Q3eO8S42!#Cj7`Q42!u:k2!#<FX!uJYhO8S43!#CZ7`Q43!uJk3!uJZk!uJWlO8S44!#CU7`Q44!uJk4!uJ~!uJ4oO8S45!#CU7`Q45!uJk5!uJY!#CZ9!uM%KQ1>fI!uM%!s,$dfH!$<'$Q3sO8S46!#CJ7`Q46!uMk6!uMC!#COW!uUEvO8S47!#CH7`Q47!uUk7!#5LC!s+$N!s+$!#CH~!#CHP39Q3;!s%-@!#eC$!#CH~!#CHOGQ2s!s%,3K!#c@$!#CH~3!$VuH2W!ve&!$#I5Q2k!$#&?!#ib2S48Q!s%+3<Q3<!wI~!wIH2u!v$&Q2{!#l];:!$df+0!#wp%38Q2<!#wSH!xxH!#w=%3F!t1'lQ38!s=0!#o^W!uS%!$bd1h!#3&32g!$bdJi!vM+k!sQ01!sx3l!vJ+f0Q1k!vI;S49!v>H!v3&f0Q1t!uq2!sr+O3O3S4:!uf%?!x66kO2Q2@O3e!ss$!v,'!v8-eO2S4;!s`3YQ2f!v;Hz!tP%<!#5`&O!#5Z$f1f0O2!u%%O!|z%2112W!sG$212O!wT6!vZ&!w,$!v[<!vXO!sp$!vY@!~mM!$/\5Q2xQ!$-xJ!{wLQ!$80:!s>&!{y^!uaHQQ1Lf1O2S4=!uk'V!#5c%1!#xK+4f3!#xK$@O1f?O6S4>!u7&UQ3O!#6#&x!#6#33:!s%,48Q48!#5b~!t^&1T!%:A$>f?O1Q1[!s,%df>O1f;!#=<$O9S4?!xI1jQ2Q!$<?$!s\5!sZ%8S4@!t1&!sc&!$-Y24A!$-YXS4B!yDLV!s/-5!#xm$!#@^D>!#@^6!so&3O!y~$!sjC2!#]q7!x]3H!s%,2pQ2p!x]3!$Eyo4C!u9&1q!x`=!x&+!$iBK4=!uV$!#t,<4E!}e,!y%&lQ4DQ4E!$+Qn4?Q!t79?!t7k!#;,&!~p-!zGY!wO+!u{&!u&4!wg>Q1>Q1LO1S4FQ1[!s1&G!wy%H!vq~!vq/!#38?Q4FQ!t_$9S4I!wAs!$Y<$AO1O1S4Jg05aDS4K!s7$6Q!$hX$!sC&LQ2P!s>&!#7h04=!$au%AO1!%L7&Q4=Q2Vf;!$avKA!s`/!{P&!se$!tv%f:!$hS1!#OE$!$hA/!v3$!$h%/!sD$E!sD%!$gz,4!%P$1[AS4M!#RX&O1Q!%OhH4M!~9&3S4N!%Oh54N!%OhY4N!uw+!%Oh1!s+$W!$gj5!uH0Q4MQ!%OP-M!$gN?!%N}54MQ!%Nt'4O!%Nt54O!%NtY4O!uQ+>!$gB:CO!$gB54!$|g'!#>Z&3!s7'!%@='g01O>f0g01O^g01P;S4Pg01PYS4Qg01Q>S4RO1O1Q4PQ4Q!s%4!sB$!s$-2S4SO2S4TO!%A6-yO2S4U!#<k6!t^'y!sC?XQ3=f7O2S4V!#=W8WQ!s%+!sY+!$;D$FO1Q1ZfEO1O2f8O2S4X!si9YQ4Y!#@t~S4Z!tj%!%O_4Q!%GJ-f3O8S4[!ts9\!#?i/!%+CN!%Mr-!$GF&!#6[$U!#<OKMQ!%F~'4]!#<[+S4^!#<^8_!%/i3!tS'yQ!sC=4V!t_N!%5s&!#>9B`!t<4S4aQ!s%+!tH&X!tHN3If7f6!tHEb!tH6cQ4c!z&-1!#BAtd!w0'!%Pf>rQ1s!z,%e!uoLO!ufCf!$}g>!%P:I!ti+9S4gQ!syD!#5h,!%O+;4]!}4'!#5`%4!#5`26Q!#4c&D!#4v$hQ1XQ2`f6O2S4iO2S4j!#4S=4i!}i9kQ4Y!s%,!#4L1GO1Q1ZfFO1O2f9O2S4l!sl9mQ4m!#NB~!#NB+!%PZ@f4O9S4n!ts9o!#4LY!$Tj3!#LR&4j!~iO!%K4&4p!zbCq!#4&;iQ!sC6S4rQ!}j$!s%&!sR&l!#34NXf8f7!#34Ds!tK6tQ4t!#34~!#31+!%Qp>f4O8S4u!#7_'!~?C4n!sQEO!#a9&1]!}k9p!}c&5!}c37!}c+E!}c%v!#X[$w!}X=!$Qa%!zt4!#ZW$!$Q\%!sE5yQ!s%+!sN%4!sN9zQ4z!}X~!#k{M5!wH'wQ!#;>5!|y&1!sB>3Q!zF8{Q!s%+!sN%4!{gOdf9f8!{gC!tD6|Q4|!{d~!$P,=!#3Z$0!#3Z$}!zH&0!zH,4vg00UGS4~O2S5!%Q285!z3%!$P\~!$P\^!y?%50!#BPP1!#BPE52!yt552!#60P3!#60E53Q!s%+!zLP4!zLES54Q54!z;3!$2lu4Q18!wL$!#5Z6MQ3XQ3^f2O1f7O3S55!%U]x55!}RRO!#qw5!#GE,Q3^f1O1f6O3S56!t&,S5!#~G456!$Bij5!#~B>!#q1456!#q1,!xX$!#k>'S58!#kA7!{j$Q!$UL$f5O3S59Q5!%40M!||M59!z^C:!w[:!#rB$T!&-:$4!wg82=!$9G%!u:%;!wg/<!wg5;!wgl<!wg>!$''$!$9Q;!#Q>+Kf<f;O2S5=Q3ef9O3S5!%]\,S5?!u85>!u8l?!u8C!$9OL!uH+5=Q3h!u?%@!u?/A!u?5@!u?lA!u?Zk!u?Bl!u?%!%Us,S5C!u?5B!u?lC!u?zo!u?%D!u?/E!u?5D!u?lE!u?Y1!$Ub>!|>%>f=O2S5FQ3sf;O3S5G!uK/H!uK5G!uKlH!uKC!$UU]4MQ5FQ3v!uJ%I!uJ/J!uJ5I!uJlJ!uJC!$8y~!$8yN4]!#X?44hQ!#F3$K!#ME8!#F0~!#F0_!#Uo&5K!#TV6Q4qQ4b!s%-sQ4s!#CE~!#CE$!$V&5!#JM;BCS5LO2S5M!#JM8NQ1k!s%5!#JM~!#JMUMQ!#IT61t!s%5!#Gb~!#Gb/MQ1:Q!#C7959Q5NO!#B~LMQ!#B6K?!#A]5!#D}'!~e%!#@[1?!#?}5!sX1!#>{B?!#>N5!shHk!sh<B!shdD!shI!#:F/?!#9h5!sk1!#8fM?!#895!wP2!s+$!#77~!#77_!~u%O!#778!~r~!~ra!#77'O!#777!~r~!~r>!$;GF4OQ4Z!u^G4d!#84'!&@,Bf3O9S5P!#Tu8p!#TdQ!vm'!#dk,O!#Sw54^!#@t34]!#@tI4_O!#Rv:4]!#Rv;!vm;!{3%5P!#:w8Q!#7#MP!#rQ6!xINMQ!&#&'5R!|s'O!}+&2!}+,!#gq$4!#gq'!&O&%]O2S5S!}?9!sa%]!sC84k!s%-WQ4W!}Y~!%H9H!%VL&5T!w[9!%;3$!#qg,S5V!wlK!%~u/!%dw&!x-%S!x-+!vZ3lQ1]!sC84r!s%-aQ4a!#3+2!#{eo5!%:~%!&#3Bf2O8S5!#~TK5R!#KE+!#J=6S5Y!{=4!u~-!#pJ+5TQ!sQD!#4D'!{b,!x'Y!v'G!%_/,5ZQ!u=K!%}`E!z]%[!ueM2OQ!%}+95R!%}+55R!%}+Z!x;&!%}+<i2X2b!$}c$X!#@<,!$;cH!#AG'8!s%$!%|^/kUS5\!sf%O!%z#&6!%z#';O!%z#$5]!$9W<!&_f-R!&^x$!&^r$!&^l$!&^f%5^Q1qf=O1Q5^!vj3\!{c$2S5_!#65$Q!%~$$!s{$Uf0Q1`g03ihS5`Q1!x]%!sc%g00@LS5af4g05k8S5bQ1[f=O1f3O2S5cO2!|:'\f4Q!s6%!#T`+d!s3'!#3A5!{J'ag05m2S5ef4!$%{%=O1Q1Z!&#o%2S5f!%?L$!t5&Q!s6'!}P0!t24S5gO3S5h!|1&U!t7$1_2S5if!%oI$5jQ4SO2S5!%WO%f2f?Q!&i8$Q1[!s,%d!t[$3^g00?QS5lO1f5Q3^Q5jO1S5mO7!#Ce9!tZ3nQ5ni2Y1!$M_$T0003011112Y!s'$!tq+Q5if3f4O2S5o!tl&!%oT$Uf1f>Q1>!v;%!vB&d!x1$3^Q!tg$4!s0$oO1S5q!tgJ!tF05f6O2S5r!tF&s!tF&3!$Ig:!tF'6!s0$rO1S5t!v/LuQ!s%+!tR/6f7O2S5v!tR&!&YK&4!%l~:!tR'7!s0$vO1S5x!tRLyQ5yi2Z3lo!$Tx$R!#:<&!#JM[Z!#z/7!#HKJ!}J/!#rFG5!%y_7!#9j&k!#8U+@!{@;1>Q1K!vd+!{|$z!sK$Q!s-$5mO8!#;sK\f!&ni$5{!#;|B|!#8j3!#?#0100S5}Q5}!|<>lQ!|$&!uW$?!|';!uW1!tm$~!uW&~O1Q5q!uWP!&Eg$60!uWB61!uWF6!#B='s!u>,!$Sd?!u>,6O2S63!u>%!s-$5t!u>P!&cC$64!u>C5!u>G6Q!s%+!uG&w!uG,!%wp;!uG17O2S67!uG&7O1Q5x!uGP!&\N$68!uGC9!uGG:Q6:n!#<v&!~ow3O!$@,+5af2Q!#<D$;O1!&Ir$!v]$!#Q#260!#=P+!{G$!#=P'Q!#=K2f!}J/!t'&>!{e%!#=6/6;!#<&8!sq-Q5aQ5ef5!#=1%!zI$Zf=!#=1%6<!%TT$!#=1&!s6'!t0,=!t09O3S6!$hH+!#9b&!{h@!#9e+5tO8S6!$f986@!s:6AQ6A!#<g@k!tO,!#6&;!#5|'Q5mO8S6B!#9]H6C!t3'!&VL'!{}>!#:o+5xO8S6D!u\9E!s:6FQ!s%+1!#<A,7f8O2S6G!#<A$6H!tS,!#J;;!tS'8Q3^Q6GO1O8S6I!tX9J!s:6KQ6K!#<@~!#<@O!|:'!#<@G6!$k$>!#7O'6?Q!#5q5S6L!#3S5MQ6M!#:e@!#=>&6BQ!#;`G6N!s`'!#6f&6DQ!#505S6O!sc6PQ!s%+!sc&H!s/'I!#6oM!&bi$6!&|JB6R!te6S!te6TQ6T!#6r~!#6r$f0!#4~%3!#4~%<O1Q1Z!#NB%2S6Uf!s,$!&#y85{!#7$+>O!#7$6!#<N'!#6s%?!#B3$!#5i0!#TM$!#7P3Q5ef6!te&?!te%!'5b$2f5!sg1X!#6R8S6YO3S6ZO1!~d%!z4-0!z4-6AQ!}W$!s%&!#31-8f9O2S6[!#31%\!#31+!$V2;!#31&9Q3^Q6[!#31$!#_57S6^!s:6_Q6_!#31~!#31O>!#31O!&D28!|i$!~O:6MQ!{O$!s%&!},&\!s/']!}6N!%};$6`!y-/a!}99b!}96c!}96dQ6d!}9~!}9-p!|m864!|m,?!|m@7!|m&@!#G1$!|+1e!|`07Q3NO2!&CA0S6fO3S6gO1S6h!{J%f2Q!#:h7iQ6i!|V0012Y!s'$!s^&1Q!#<z7j!sE&3Q!{\8kQ!s%+!sN%!#sA'!$Sz<!|y+:!s0$if9f:O!&c`$6l!#?qImQ6m!||3!#i;YZ!#sn_!xR/!||I!%kl7S6n!|K%f2Q!#9M7oQ6o!#<l>f1Q!#;l7!#Pi%f3Q!|98qQ!s%+!sN%!#>a&6l!}zN!%|L$6r!#<2Bs!#>SFtQ6t!}t~!}t,6B!}t98!}t,@!}t@8!}t&A!#O^$!}P1u!}t08Q2CO2!&3O0S6vO3S6wO1S6!$ZI&2!#9g8yQ6y!}t:4xQ!$Zh-!$ZL+!|$~!|$L@!|$Pw!yL9z!|$,!#8P6{Q6{!|$C!#CC6|!|$,!zV5S6}Q!s%+!|$+!{wL!%x^$6~!x[-7!'6f87!#YX4S72Q72!{i~!{i,!#4k&5!s%$!{m1Q!#z5%0!{h>9!{h&BO1f8!{h273!{h09Q1\!$zG$!sJ/4O3S75O1S7!%ku%!{L9S7!#d9$!$=R7R!#zf&!{O~!{O?!v@&!{JH7!&B7878Q6sQ6s!{-0!ut-9Q6bQ71!s%,!zIM!$P\$7:!#7BA7;Q7;!z23!vmp!z2+!#s_$!z'1r!y{>:!y{&CO1f9!y{3<!y{0:Q1x!$sv$!sJ/=O3S7>O1S7?!y{?!x_H!xWL!#T-7S7@!x/%!xW9O!$/m57!%`a46`Q76!t|G7!#xl&S7Ag06\^S7B!t&0!'<[46~!$0qI7!#{?&pB012Yf0O1S7CQ7C!uQ&1!#722!u947!t5H9!t5/!$[>66a!v?7!u;I6b!t+/F!u;%D!$Wv=5\!&#a%7!&L<,S7F!tQ47E!$NOj7F!y`7!u-&i2[2e!%:`$[i2\2e!&1I$\S7!#~2$!$@/'S7HQ7HQ3kQ!s@5IQ7!'$1$!$So;5\f?f>O2S7J!um/K!um5J!umlK!um>S7L!u;$!s+%!$A6$Z!s+$!$A0,S7M!uL'8Q14Q7!sT/!$Ad9S7N!z~$!$AgypB212L!#P=I6h!#4\>!#;V~!#;V`!#M%26nQ6RQ6R!#5J8Q69Q6b!s%-!#;N'!#:#~3e!#A2Q76!$Es,!#@-5O!$FI<!#@-~!#@-Q78!$F$,!#?N5P!$FV<!#>U~!#>UE7?!wF?!#=QN7@!uz?!t^+7AQ7B!$Dm46~!$N<2!#;A%QQ7Q!#;AK!%a;G7P!t[%S7R!$TLB6`!$TL7S7S!$Se=7E!s[3[!#93&T!#8q2UQ7UQ3kQ!s@5VQ7V!#930?!#8b5!t6+S7W!#7`FX!#7`0W!#7`FY!#7`~!#7`S!zk=!#30~!#30`!#7`5!|9>!#32~!#32=!$M?F!#oGC6WQ6XO3S7ZO1S7[Q6EQ6E!wu:6@Q6J!s%-^Q6^!wu-1!wu~!wuE!#lXO7!#lX7S7\Q6OQ6O!xU0!#l[,LQ6S!s%-cQ6c!xU3!#WDte!uT+!#=768!#=736x!#=7@]!#=7~!#=7k6z!#=7@^!#=7~!#=7F7R!#QU06w!#N<4QQ6x!#N<Gz!xY'!#<X7r!#<X9_Q7_!#<XHQQ7]!#<XG^O!#Ps7?!#DF5!#<U7`!#<U>:!#<U;a!#<;2bQ7bQ3kQ!s@5cQ7c!#<U@5\!${P$!#<[/d!#<[Fe!#<[0d!#<[Ff!#<[~!#<[7!#7z:7[!#<[~!#<[~!#7d07\!#<[~!#<[}!$<~C6;Q6=O3S7gO1Q!$9z2!$'X/CQ!$7c-!$6=~!$6=~O1Q7!#x47Q!$5[>6NQ!$4B-!$2g~!$2g,e!$$S[6e!#[Q-hO1S7iQ!$#N>6jQ!#~n-!#}Z~!#}Z~O1Q7!'K^87jQ!#}>2!{D0pQ!#|^-!#{/~!#{/h6u!xP/kO1S7lQ!#z&]!#6j~!#6jD!#z&O7!'O{7S7mQ!#yf2!xP0|Q!#y--!#wn~!#wng7!%OM,S7nO1S7o!#w,@p!#w,~!#w,~!#w,1!'S187q!#w,3!ut0r!#w,2!#v4~!#v4X7<!xA/sO1S7t!#uK~!#uK0s!vu9u!#uK3!tP/!uY'!#tG-!&v%46`Q7o!#ICGq!#:x%S7vQ!#t@Pp!t-Hr!#JK47DQ!#pn$!#pZ$7MQ!#m^~!#m^Q7i!#m^~!#m^~!#m^07j!#m^3!#?E/!#m^~!#m^lo!#WM@w!#WM~!#WMk7q!#Kr3!u<0x!#WM~!#WMF!#6#;7t!wF?!#5dN7u!uz?!t^+7vQ!#m2Pw!#43Gx!t/%S7y!#46/SQ!#kq$!#k]$7XQ!#j4~!#j4Q7i!#TW~!#TW~!#463!xg>!#TW~!#TWa!#j4F!#>{,zO1S7{!#j9~!#j9~!#j9R!&|$87|!#j93!#Ig/!#j9~!#j9k7l!#9j@}!#9j~!#9jlm!#9j@~!#9j~!#9jF7y!#FC1k!#FC4QQ7l!#8-Gm!xY'!#ieP}!t'H~O!#F@4`Q!#hL$!#h8$7eQ!#fa~!#faR{!#90~!#90~!#fa1|!#90~!#90}!#faF!#90+80!#ff~!#ff~!#ffS8!$TD7!#ff3!us0!#ff~!#ff<!xTF!%@a<!xT&5dQ5gO3S81O1!x3$C!uZ:1!$pZ$!%<`%!%3^?!%3X'Q5qO8S8!$]X7!s74S83!yx%!s%'!$rF'!yY~!yYL!%9rO8!'8`7!y=$N!v}-!%7]=82Q!%6#G8!zW&!s%'!$qW'!#@<~3eQ!$y<[!#3X$Q6YO3S85!$wuP!$vO~!$vO~O1Q8!$['7!$vO3!us0!$vO0!$tq~!$tqi!xJ'fO3S86O1S87!#sD~!#sD~!#sDQ8!'8:7S88!#sD~!#sD~!#sD8!xP+vO3S89O1S8:!#sD~!#sD~!#sDQ89!xP9;!#sD~!#sD~!#sD7!xO'74O3S8<O1S8=!#sD?8>!#sD~!#sD~!#sD08!&<W7S8?!#sD?8@!#sD~!#sDh!xA+=O3S8AO1S8B!#sD~!#sD/8!&;{7S8C!#sDR8!&BD46`Q8=!t|G8?!#@D%S8D!#sDP8>!t-H@O!#T&4!#sD~!#sDb87!#sD~!#sD~!#sD088!#sD~!#sD~!#sD,8=!#`X?8E!#`X~!#`Xk8?!#`X?8F!#`X~!#`XF!#6#;8B!wF?!#5dN8C!uz?!t^+8D!#sDP8E!#43G!ug&S8G!#sD~!#sDo87!#a:~!#a:~!#463!#a:~!#a:|!#T]LXO3S8HO1S8I!#sD~!#sD~!#sDQ8!&NG7S8J!#sD~!#sD~!#sD,8:!#9j@K!#9j~!#9jl;!#9j@L!#9j~!#9jF8G!#FC19!#FC4QQ8:!#8-G;!xY'!#sDO8K!t'HLO!#F@4!#sD~!#sDb8I!#90~!#90~!#4408J!#90~!#90}!%q#D!#90&=O3S8M!#sD~!#sD~!#sDTM!#9,6!#sD~!#sDZ!#ffc1!#xl+NO1S8O!#fk~!#fk~!#fkRN!#>X8P!#fk~!#fk~!#fk/8O!#fP~!#fP~!#fP08P!#ep~!#ep~!#ep-8O!#eU@Q!#eU~!#eUk8P!#du@R!#du~!#duW8Q!#UPOP!#cVSNO2S8S!#UD5!%7nG8PO3O3S8TO3eS8U!#c\Q!uRH8RO!#c\~!#c\l!{j~!{jd!#V$3P!#c8~!#c8~!#c8-O!#PL@V!#HN~!#HN7S8W!#4EY!#PO?X!#HO~!#HO;S8Y!#4H?V!}tHX!sq%Z!#bQ$U!#bQQVO2Q8ZO3S8[!#b+~!#b+g!z-~!z-;!~^T!ya~!ya?!#a<`8O!#`y~!#`y~!#`y08P!#`A~!#`Ay8WO2Q!~h08[f0Q!#>q4Q!#>q$8T!#[bT!~D'!#[=~!#[=g!~A~!~Ah>!~A~!~Ah!#ZM:8O!#Z5~!#Z5~!#Z508P!$Mv~!$Mv~!$MvB!#Yc&!$M{$\!$M{A!$Lq~!$Lq~!$Lq5\!#_-8!$Lq=!$L:~!$L:=!xTG\f!,ih$8]!x],;!x]8!&Us-f3!%zE%<O1f2O2S8^O!&m%,3Q!s6%!#_m&!s0'!$S-2!sy,6V!%zy+!&H]$!sdCO3S8_O1Q83Q83!w>:1!&Fd,2f3O2S8`!&Fd$8a!$UD+>f=!xs+!&J:%d!uz$!$UD&3Q3^Q8`O1S8bO8S8!,cR7!s75!{u$!s%'!#4z'!{V|S8d!{YN;!{YP_!#b68eQ84Q84!wD>lQ!w0&lQ8c!t7E!xr&_!xk2!tG4f!$V?D!}G%!s%'!#7%'0!#Aq~!&}]/!wU\8eQ62Q62!vuI!{#?!&eD0!{f$g!sK$Q!s-$8bO8Q!vjH5}!s%,66Q66!vj~!vj'g012mQ1Bf=O!-d2$0I!s1$!&~o28]!&~o%=O1!,xV$f9Q8]f6f7!&~nK=!s_-!y~'!se$!#\W,2i2]2hi!s2$]!s+$K!&}t$!x4$!&~<16]CS8h!&~<'!&}|:!&#b38h!#76&!,2D-8!,2D48!,2Dk8!,2D=S8keQ8ke!tK6!w95i!w9[i!w9>^2m!-${$^i2_2e!s2%_!w?1!wB3^`S8l!%\<&O!'&Z&8!'&Z'!&i>$3!wYKl!+?Q'8!,4P-8!%=M48!,4Pk8!,4P=S8oeQ8oe!tK6!w[$?O1!-%J&Q8mf8f9!w[L?!s_-!w[+9!w[4`3hi!wP%`i2a3lo!s3%!%`V$_!w@'!-+w96`=S8p!|%+!-+_H8p!{~'q!-+_58q!-+_Y8q!u\+8!+Ct5!-+Z;8pQ!-+Q'!-+9:!y_5p!+Yc&8!&Oc,S8s!y^5r!y^ls!y^?teQ8te!tK6!+Jp38rf:!+JoW!ua&!+Jo0!y^'b2en!s2$bi2c2e!'6D$ci2d2e!-_4$d!y=%n0!+J{C5!z%8aZS8u!%fH+!wtPu!'>9$f1O4S8v!ww/!%lt48v!wwlw!ww?xeQ8xe!tK6!ww5v!ww[v!ww>e2m!&<-$ei2f2c!s2%fi2g2m!&<:$gi2h2c!s2%h!'TS-!~i+!';,2mOS8y!#7S-!+OfG8y!#7;+z!+Of58z!+OfY8z!uu+!-xP3i1c!s1$i!~{6!uM0Q8y!+Ok`8y!+Ok+8{!+Ok58{!+OkY8{!uV+!+OkP8{!#MH&!+Ok,`Q2Y!xG&8yf1f0f5!su&!%p`$ES8|!,q-+!,a1&8}O1S8~!sv'!+Nr$!-7/-8|Q!+96>!+w79!+O<%!so'GO1!ti17!ti290Q!,<57!-6{:91Q!s%+!t@&X!t@0H!t@38!t@32Q!,<n7!,qf%!t@53Q9!,x,~!,x,&!+P6%0Q1!-7C,D!uD34!uD34Q!-tU:f3O8Q4\!,qa~!+QC9!#6^C}!#6^6!so'y!#QYJ8y!+Q{+9!-g1-9!$v-89!,rbE2jQ8|!,=P:!+Aq&9!,r27!{v6!+R`N8y!+R`'S9!+,DB9:!uAH90!,E}:!-4\&9;!t-9!-e>1S9=Q!s%+!uP&X!uPN!+ShI9>!uMI2!,Gk:!,|c&9!,th89!,nw29AQ9!,|u3!#o#g!$#b&9B!#Uz+!/#;>!}d$!voK!'C,B9!}s&Q!-7$$94!-%v:!+];&9!,{n&4eQ9C!#W34!+l_\5PQ!t\/!t7,g!t7kO!~^$E!-5+-!-3h,D!-3h&!-3e4!#<<6!#;X3f!#;PB7!#;PAf3Q!#;'@!-2p49FQ!s%+!#;'0f4Q!#:^@!ss6GQ9G!#:^~!#:^%!'h<%!#:^%f0Q!#:9@7Q5Q!#:9Y!xZ+O!+[h:9!-t<,!xG$4!#A]66!#<:2H!,{h+!-zf&9IO1S9J!wM'i!#?R&jQ9H!-D8:!-F]&9KO1S9L!wV3M!xB2Q9?O1S9N!sN3OQ!s%+!sW&l!tL,!u?09!u?3P!,G^:!,|`&9QO1S9!,;=29SQ9S!#@y~!#@y&n!#@y/98Q4o!-2p~!-2p4!&uqE9I!#6Y8!'2[&4i!#=pN!+]g&9U!#7aB!#>oE9!&bH7S9W!x>3XQ9A!s%,!u-&l!#=NN!+^&H9Y!u'FQ!sa9Z!u'3[Q9[!#=%~!u~'uQ9!/MY%Q1lQ98!s>1!#;Hl4n!t7:n!t7k!#PP$f!+_b;9U!#5]%5!#5]%90f8f7!#5@$EO1fDO6S9\O1S9!+jy&!-2&&9;O1S9^!#;$6!+_L$!#3K4_Q!s%+!sN%4!#4e9:!#4e2`fJQ1>!#O%$[!s,%dfG!,UE$f9O8S9a!#:}4bQ9b!#4b~O!$$SJf5!{kF!$$F7S9!+hW%f1Q9:Q!#HK2!sB&3Q9YQ!|=5dQ!s%+!sN%4!~>O!+`Y%S9e!~AA!uQF!'@R7!t|3fQ9f!~;~!$T$,5!#Zm4!+a9'9!,Sz&0Q9!'Fp$!$OF7!+==~!+==I9c!#9\N!+`^G!#8MP!+`GF9hQ!s%+!z:P!+`GF9iQ9!-j^~!yI'4Q!-2H09\!#h04y!+[u0Q9!&T[G9c!#f@-!-2@$9jQ!+Lq6!t0&!+Zk+9k!v=,S9l!ta49k!#ikj9l!wE7!u0/!+ZkB8yQ!+Zb+9!#wM-9!#wM49!#wMk9!-+wZ!u?C!+Zb$9o!u?/p!u?5o!u?lp!u?Zk!u?B!+Zb$9q!u?/r!u?5q!u?lr!u?z!+Zb$9s!u?/t!u?5s!u?lt!u?Y1!',q>8yQ!+ZY+9!&Kx-9v!uB5u!uBlv!uBC!+ZY]!uJ&!+ZY$9!-0{-9!-0{49!-0{k9!-0{J!s+$!+JH~!+JHB9!$T6$Uf4Q9J!#?X~!#?Xa4Q9TQ9VQ9>!s%-YQ9Y!#<p~!#<p$!+Yr5!#C-1`!#iJD1O8S9!-0v+!#XX@3O8S9zO1S9{Q!s%+!s_&!#KR?4O8S9|O1S9}Q9}!#DZ~!#DZr9!-0vY9!&3t89~Q!s%+!sjE!-0v8:0Q:!-0v~!-0v&4Q!#BS3!yeC!-0v+:1!#BY7`Q:1!,zPi:!-0v`!#S`/;!#S`1:2!,}%:<f;!-1;$:3!#C%7`Q:!--oj:3!#<;X!ug:!uJBhO8S:4!#C47`Q:!--oj:4!uJZk!uJWlO8S:5!#C?7`Q:!--oj:5!uJ~!uJ4oO8S:6!#CJ7`Q:!--lj:6!uJY1!-1;;!|~0=!|~37fMQ1>fK!uj%!s,$dfJ!$CZ$!-1X$:8!#Cr7`Q:8!ujk8!ujC!-1XZ!uUBvO8S:9!#C}7`Q:9!uUk9!#6-C!s+$!#D&~!#D&V9LQ9N!s%-R!#dq$!#D&~!#D&OWQ9@!s%-Z!#bQ$!#D&~3!$cmH8!$qm%!#}<6Q9!$9G@!#i82S::Q!s%+9OQ9O!wI~!wIH9B!v$&Q!+hD99U!#jm%!-1X09K!-1Xw9V!t1'lQ9K!s=0!#noW!uS%!%9\09!#8E5!/m>J97!vM'98!sQ0!-1X299Q49O2Q!-0?:9U!'3E,!se$!sB&!-0/39e!-0/$!-/_c9!/;S%!#{B%!-/_i98Q!-/_f!$/;'!$'V0Q9D!$'7K!y~L!$2;;!s>&!z$^!uaHy!+ms+:;!#3X&!+ms,!#v&$4f!/X6'!/9'&:<!u9&!+mW'`Q9D!#4039M!s%,::Q::!#3k~!w}'T!w}0!#@823!#@80!/P9:!+jO&:=Q5U!-/8Y:>!xuK!+n>7!#>>C!&/:7!so']!yW$!#QHCD!sj7!x43X!s%-=Q9=!x43!$>-o:?!{j'!$AVK:!&R%,!uF7S:@!|r,:=!t-,:@!$=@oTQ!t79T!t7k!#8A&!}}-!y{Y!w'/!u&9Z!v;~!v;0[!v;s!/e4'O1Q4K!+pm%!+py<:;!+py5:;!+pyZ!zJ&!+py>j2fc!s2$j!#KK,!+pyQ!/n\8nlS:A!si%!$hcK:!#8P$2S:B!$hc5:B!$hcY:!/r#+!$hcO:A!$hcD!$\a$!/mh6:A!/mh&:C!/mh5:C!/mhY:C!uD+!/mhP:!+XP&!/mZ/Q2YQ:Af!/mU3:DO1S:!-Q@%!-T+,!/mF':AQ!/mFU!/m<5!so%!$Ha4!/m<::FQ!s%+!s{&!/lw4!s{%!vi$!/lwG:GQ:!$H$~!$H$&!/k};:!/`b@Q2d!$[C~!/kGY:D!#>6=!/kGL:A!/kG&:H!#<,+S:!$C<8:!/KtE2jQ:A!/kBB:K!#?XE!uB&^!uBN!/kB%:L!#>IBM!u?K!/kBA:!%m}8:!y12S:PQ!s%+!uN&a!uNO!/kBF:Q!uKK!/kBA:R!t-9S!uK3TQ:T!#D5~S:U!vL'!/jvK!#7K%!vE>!#U&,!v,%!/jvA:!,2m&2yQ:V!#AEn2{Q!t\/!t7,|!t7kO3O3S:X!$Zt1!/gL6!#:B6!#9{3f!#9sB!/gLE!#9k@!$Yp4:YQ!s%+!#9k0f4!#9cA!ss6ZQ:Z!#9c~!#9c&!/gL2!#9[@7Q!/g/[!xK+!/g/;:!+oX%!$Ze'3!#?c+!/g/3:[O1S:!+d#&!/f}-:A!/f}B:]O1S:!#bB3_!w}2Q:RO1S:`!sN3aQ!s%+!tL&>!tL0!/f`A:bO1S:c!s|3dQ:d!x_~!x_'!/f:1:KQ!/eu~!/euY:[!#5h8!'lw$!/euN:A!/eu&:f!#6nBg!tgF]!sa9h!x<3iQ:T!s%,!u+&>!u+N!/elG:!-;lE:!/O-7S:!&{72:lQ:l!#;k~!u|'MQ:J!tt%Q1lQ:K!s>1!#:Sl3B!t7:B!t7kO!#jD&!/e'9:f!#sP'!#4w'!/e'3:mO1S:!+dL$!$Z#+:NO1S:!/a96!$Z#%!#3G4pQ!s%+!sN%4!#4D/!/e'A:q!#9z4rQ:r!#4A~!#uBN!{NEm!{N9!+~I%f1Q:MQ!#Fn2!sB&3Q:jQ!{x5tQ!s%+!sN%4!}wO!/dz$:u!}zA!uOF!/P47!tz3vQ:v!}t~!$Y`=!#6a$0O2S:w!{V&0Q:!$lb$!$Y^~!$Y^^:s!x8N!/dzn!#8$$!/dzD:xQ!s%+!z2P!/dzD:yQ:y!wO~!yA'!/dz2:m!#y63!v{$Q!/du':n!x2G:sO!$+d,!$YV$:z!$Kn7!t-&!/dk&:!%&#,S:|!t]5{!$Kpj:!$A27!u-/!$YTB:AQ3dQ3eO2S:}!u,/~!u,5}!u,l~!u,C!$YRR!u=&hO2S;!,Gs,S;!$B?4;0!u=k;1!u=Zk!u=BlO2S;!+eQ-;!$A}4;2!u=l3!u=zoO2S;4!u=/!$?L4;4!u=l!/G8p!u@,rQ3sO2S;!-E8-;!-E84;!-E8k;!/DTC!$YJ]!uH&vO2S;!,LL,S;!$<I4;8!uHl!$<D~!$<Do:H!#Uk':\!#?B~!#?Ba3Q:eQ:gQ:Q!s%-jQ:j!#<`~!#<`$!$YH5!#Bp1`!#gSD1O8S;!uE$!#WuE3O8S;;O1S;<Q!s%+!#K8F4O8S;=O1S;>Q;>!#DD~!#DDr;:!|@7!s^F!%G`8;?Q!s%+!sjE=!sj9@Q;@!#CW~!#CW'!#BE3!yeC!$YH+;A!#BM7`Q;A!$J@i;!-LBC!$YH?:A!/c@C;B!#BZ7`Q;B!u:kB!#;rX!uJYhO8S;C!#Bg7`Q;C!uJk!-Nam!uJElO8S;D!#Bt7`Q;D!uJkD!uJ~!uJ4oO8S;E!#C%7`Q;E!uJk!-Q8p!uM%!/c@B;F!#C67`Q;F!uMkF!uMC!$Xf[A!/c@C;G!#CC7`Q;G!uUkG!#5LC!s+$!#CH~!#CHV:^Q:`!s%-c!#cX$!#CH~!#CHOhQ:S!s%-k!#aU$!#CH~3!$L5H:C!ve&!#{=5Q:K!#zv?!#gw2S;HQ!s%+:aQ:a!wI~!wIH:U!v$&!/c@::f!#iT%!$Xf0:]!$Xfw:!/]K'lQ:]!s=0!$Xfk:I!#?<4H!#OGI:J!vM':K!sQ0!$Xf2:L!$Xf@:f!$XfJ:u!$Xfi:H!tx'U!u4$!$Xfh:K!$Xfg!$,<+!/aG0:W!/aGx!$0,8{!$0,\!uaNA!&-b&;I!uk'!/aG2:Af!/aG3;J!u7&!/aG,:W!#4-3:_!s%,;HQ;H!#3i~!t^&!/`y4:A!/`yB;KQ!/`\[;L!xYL!/`\V;!-hA7!so&3O!y;$!sjC:W!sj7!wr3i!s%-PQ:P!wr3!$;;o;!%ca$lQ!/`8L;!-lU,!uF7S;N!|V,;K!t-,;N!%ZBo?Q!t79?!t7k!#7}&!}a-!y{Y!w'/!u&9H!v;~!v;0I!v;s4JQ!/^y'!/^m<;I!&6&5;I!/^mZ!zA&!/^mri2k1mi2l2a1i2m2a!sU%W010:31!|[$41232!s1%F!s9&F12W21!|n$]2112L12k3!s-%!s9'E12F4112l12:12m126!sb,i!sG'f0O1!u3-5!s+$9i2n1!#L~$ni2o2wv!s2$o!s+$4i2p2w!&D+$p!s+$=i2q2f!&=f$qo").
Qed.

Definition bkey (e : expr) : option nat := first_var e.
Record binfo := BI { bi_base : expr; bi_br : option (Z * Z) }.
Record ntab := NT { nt_vars : list (list (expr * positive)); nt_other : list (expr * positive); nt_next : positive; nt_info : ptree binfo }.
Definition nt_empty : ntab := NT [] [] xH PTLeaf.
Fixpoint alookupE (l : list (expr * positive)) (b : expr) : option positive :=
  match l with
  | [] => None
  | (b', id) :: rest => if expr_eqb b b' then Some id else alookupE rest b
  end.
Definition nt_bucket (t : ntab) (k : option nat) : list (expr * positive) :=
  match k with Some n => lget (nt_vars t) n | None => nt_other t end.
Definition nt_add (t : ntab) (k : option nat) (p : expr * positive) (bi : binfo) : ntab :=
  match k with
  | Some n => NT (lset (nt_vars t) n p) (nt_other t) (Pos.succ (nt_next t)) (pt_set (nt_next t) bi (nt_info t))
  | None => NT (nt_vars t) (p :: nt_other t) (Pos.succ (nt_next t)) (pt_set (nt_next t) bi (nt_info t))
  end.
Definition intern (bc : bctx) (t : ntab) (b : expr) : positive * binfo * ntab :=
  let k := bkey b in
  match alookupE (nt_bucket t k) b with
  | Some id => (id, match pt_get (nt_info t) id with Some bi => bi | None => BI b (base_rangeB bc b) end, t)
  | None => let id := nt_next t in
            let bi := BI b (base_rangeB bc b) in
            (id, bi, nt_add t k (b, id) bi)
  end.

Definition NTI (bc : bctx) (t : ntab) : Prop :=
  (forall k b id, In (b, id) (nt_bucket t k) ->
     k = bkey b /\ pt_get (nt_info t) id = Some (BI b (base_rangeB bc b)) /\ (id < nt_next t)%positive)
  /\ (forall k b id id', In (b, id) (nt_bucket t k) -> In (b, id') (nt_bucket t k) -> id = id').

Lemma nt_bucket_empty : forall k, nt_bucket nt_empty k = [].
Proof. intros [n|]; cbn; [unfold lget; destruct n; reflexivity | reflexivity]. Qed.
Lemma NTI_empty : forall bc, NTI bc nt_empty.
Proof. intros bc. split; intros; rewrite nt_bucket_empty in *; contradiction. Qed.

Lemma alookupE_Some : forall l b id, alookupE l b = Some id -> In (b, id) l.
Proof.
  induction l as [|[b' id'] rest IH]; cbn; intros b id H; [discriminate|].
  destruct (expr_eqb b b') eqn:E.
  - injection H as <-. apply p_expr_eqb_eq in E. subst. left. reflexivity.
  - right. apply IH. exact H.
Qed.
Lemma alookupE_None : forall l b id, alookupE l b = None -> ~ In (b, id) l.
Proof.
  induction l as [|[b' id'] rest IH]; cbn; intros b id H; [tauto|].
  destruct (expr_eqb b b') eqn:E; [discriminate|].
  intros [X|X].
  - injection X as -> ->. rewrite p_expr_eqb_refl in E. discriminate.
  - exact (IH _ _ H X).
Qed.
Lemma nt_add_bucket : forall t k p bi k',
  nt_bucket (nt_add t k p bi) k' = if okey_eqb k' k then p :: nt_bucket t k' else nt_bucket t k'.
Proof.
  intros t [n|] p bi [m|]; cbn [nt_add nt_bucket nt_vars nt_other okey_eqb]; try reflexivity. apply lget_lset.
Qed.
Lemma nt_add_next : forall t k p bi, nt_next (nt_add t k p bi) = Pos.succ (nt_next t).
Proof. intros t [n|] p bi; reflexivity. Qed.
Lemma nt_add_info : forall t k p bi, nt_info (nt_add t k p bi) = pt_set (nt_next t) bi (nt_info t).
Proof. intros t [n|] p bi; reflexivity. Qed.

Lemma intern_ok : forall bc t b id bi t',
  NTI bc t -> intern bc t b = (id, bi, t') ->
  NTI bc t' /\ bi = BI b (base_rangeB bc b) /\ In (b, id) (nt_bucket t' (bkey b))
  /\ (forall k p, In p (nt_bucket t k) -> In p (nt_bucket t' k)).
Proof.
  intros bc t b id bi t' [HA HB] H. unfold intern in H.
  destruct (alookupE (nt_bucket t (bkey b)) b) as [id0|] eqn:HL.
  - injection H as <- <- <-. pose proof (alookupE_Some _ _ _ HL) as HIn.
    destruct (HA _ _ _ HIn) as (_ & Hinfo & _). rewrite Hinfo.
    split; [split; assumption|]. split; [reflexivity|]. split; [exact HIn|]. intros; assumption.
  - injection H as <- <- <-.
    split; [|split; [reflexivity|split]].
    + split.
      * intros k b0 id0 HIn. rewrite nt_add_bucket in HIn. rewrite nt_add_info, nt_add_next.
        destruct (okey_eqb_spec k (bkey b)) as [->|NE].
        -- destruct HIn as [X|X].
           ++ injection X as <- <-. split; [reflexivity|]. rewrite pt_gss. split; [reflexivity|lia].
           ++ destruct (HA _ _ _ X) as (H1 & H2 & H3). split; [exact H1|].
              rewrite pt_gso by lia. split; [exact H2|lia].
        -- destruct (HA _ _ _ HIn) as (H1 & H2 & H3). split; [exact H1|]. rewrite pt_gso by lia. split; [exact H2|lia].
      * intros k b0 id0 id0' H1 H2. rewrite nt_add_bucket in H1, H2.
        destruct (okey_eqb_spec k (bkey b)) as [->|NE]; [|exact (HB _ _ _ _ H1 H2)].
        destruct H1 as [X1|X1]; destruct H2 as [X2|X2].
        -- congruence.
        -- injection X1 as <- <-. exfalso. exact (alookupE_None _ _ _ HL X2).
        -- injection X2 as <- <-. exfalso. exact (alookupE_None _ _ _ HL X1).
        -- exact (HB _ _ _ _ X1 X2).
    + rewrite nt_add_bucket. destruct (okey_eqb_spec (bkey b) (bkey b)); [|congruence]. left. reflexivity.
    + intros k p HIn. rewrite nt_add_bucket. destruct (okey_eqb_spec k (bkey b)); [right|]; exact HIn.
Qed.

Lemma nt_same_eq : forall bc t b1 id1 b2 id2,
  NTI bc t -> In (b1, id1) (nt_bucket t (bkey b1)) -> In (b2, id2) (nt_bucket t (bkey b2)) ->
  Pos.eqb id1 id2 = expr_eqb b1 b2.
Proof.
  intros bc t b1 id1 b2 id2 [HA HB] H1 H2.
  destruct (HA _ _ _ H1) as (_ & I1 & _). destruct (HA _ _ _ H2) as (_ & I2 & _).
  destruct (Pos.eqb_spec id1 id2) as [<-|NE].
  - rewrite I1 in I2. injection I2 as <-. symmetry. apply p_expr_eqb_refl.
  - destruct (expr_eqb b1 b2) eqn:E; [|reflexivity]. exfalso. apply NE.
    apply p_expr_eqb_eq in E. subst b2. exact (HB _ _ _ _ H1 H2).
Qed.

Record stx := STX { sx_a : saddr; sx_w : nat; sx_v : expr; sx_sp : sprep; sx_bid : positive; sx_br : option (Z * Z) }.

Fixpoint mk_stxs (bc : bctx) (log : list sentry) (t : ntab) : list stx * ntab :=
  match log with
  | [] => ([], t)
  | SE a w v :: older =>
      let '(sxs, t1) := mk_stxs bc older t in
      let '(r, t2) := intern bc t1 (a_base a) in
      let '(bid, bi) := r in
      (sxs ++ [STX a w v (mk_sprepB bc (a_base a) (a_off a) (elen w)) bid (bi_br bi)], t2)
  end.

Definition obrB (bc : bctx) (K : kentry) : option (Z * Z) :=
  match kbase K with Some kb => base_rangeB bc kb | None => None end.
Definition g1cB (bc : bctx) (sx : stx) (K : kentry) : list kentry :=
  fst (fst (prune1pcB bc (sx_sp sx) (sx_a sx) (sx_w sx) (sx_v sx) K [] (obrB bc K))).
Fixpoint chain_slow (bc : bctx) (sxs : list stx) (l : list kentry) : list kentry :=
  match sxs with
  | [] => l
  | sx :: rest => chain_slow bc rest (flat_map (g1cB bc sx) l)
  end.
Fixpoint chainK (bc : bctx) (sxs : list stx) (K : kentry) (same_of : positive -> bool) (br2 : option (Z * Z)) : list kentry :=
  match sxs with
  | [] => [K]
  | sx :: rest =>
      match prune1pcK bc (sx_sp sx) (sx_a sx) (sx_w sx) (sx_v sx) K (same_of (sx_bid sx)) br2 with
      | PKeep => chainK bc rest K same_of br2
      | PRepl l => chain_slow bc rest l
      end
  end.

Fixpoint chainK2 (bc : bctx) (sxs : list stx) (K : kentry) (okb : option expr) (same_of : positive -> bool) (br2 : option (Z * Z)) : list kentry :=
  match sxs with
  | [] => [K]
  | sx :: rest =>
      match prune1pcK bc (sx_sp sx) (sx_a sx) (sx_w sx) (sx_v sx) K (same_of (sx_bid sx)) br2 with
      | PKeep => chainK2 bc rest K okb same_of br2
      | PRepl l =>
          match okb with
          | Some kb =>
              flat_map (fun K' => match kbase K' with
                                  | Some kb' => if expr_eqb kb' kb then chainK2 bc rest K' okb same_of br2 else chain_slow bc rest [K']
                                  | None => chain_slow bc rest [K']
                                  end) l
          | None => chain_slow bc rest l
          end
      end
  end.

Fixpoint entriesV (bc : bctx) (sxs : list stx) (kn : list kentry) (t : ntab) : list kentry :=
  match kn with
  | [] => []
  | K :: rest =>
      match kbase K with
      | Some kb => let '(r, t') := intern bc t kb in
                   let '(bid, bi) := r in
                   chainK2 bc sxs K (Some kb) (Pos.eqb bid) (bi_br bi) ++ entriesV bc sxs rest t'
      | None => chainK2 bc sxs K None (fun _ => false) None ++ entriesV bc sxs rest t
      end
  end.
Fixpoint stores_part (bc : bctx) (sxs : list stx) : list kentry :=
  match sxs with
  | [] => []
  | sx :: newer => stores_part bc newer ++ chainK2 bc newer (KWord (sx_a sx) (sx_w sx) (sx_v sx)) (Some (a_base (sx_a sx))) (Pos.eqb (sx_bid sx)) (sx_br sx)
  end.
Definition carryV (bc : bctx) (log : list sentry) (kn : list kentry) : list kentry :=
  let '(sxs, t) := mk_stxs bc log nt_empty in
  stores_part bc sxs ++ entriesV bc sxs kn t.

Definition carryK0 (bc : bctx) (log : list sentry) (kn : list kentry) (hints : list bool)
  : list kentry * list sidecond * list bool :=
  match log, hints with
  | [], _ => (kn, [], hints)
  | _, [] => (carryV bc log kn, [], [])
  | _, _ => carryB bc log kn hints
  end.

Definition FM (fk : list kentry) (s : sentry) (l : list kentry) : list kentry :=
  match s with SE a w v => flat_map (g1 fk (mk_sprep fk (a_base a) (a_off a) (elen w)) a w v) l end.
Fixpoint chainRo (fk : list kentry) (sxo : list sentry) (l : list kentry) : list kentry :=
  match sxo with [] => l | s :: newer => chainRo fk newer (FM fk s l) end.
Definition kw (s : sentry) : kentry := match s with SE a w v => KWord a w v end.
Fixpoint SPRo (fk : list kentry) (sxo : list sentry) : list kentry :=
  match sxo with [] => [] | s :: newer => SPRo fk newer ++ chainRo fk newer [kw s] end.

Lemma flat_map_app' : forall (A B : Type) (f : A -> list B) l1 l2, flat_map f (l1 ++ l2) = flat_map f l1 ++ flat_map f l2.
Proof. intros. rewrite !flat_map_concat_map, map_app, concat_app. reflexivity. Qed.
Lemma FM_app : forall fk s l1 l2, FM fk s (l1 ++ l2) = FM fk s l1 ++ FM fk s l2.
Proof. intros fk [a w v] l1 l2. unfold FM. apply flat_map_app'. Qed.
Lemma chainRo_snoc : forall fk sxo s l, chainRo fk (sxo ++ [s]) l = FM fk s (chainRo fk sxo l).
Proof. intros fk sxo. induction sxo as [|x rest IH]; intros; [reflexivity|]. cbn [chainRo app]. apply IH. Qed.
Lemma chainRo_app : forall fk sxo l1 l2, chainRo fk sxo (l1 ++ l2) = chainRo fk sxo l1 ++ chainRo fk sxo l2.
Proof. intros fk sxo. induction sxo as [|x rest IH]; intros; [reflexivity|]. cbn [chainRo]. rewrite FM_app. apply IH. Qed.
Lemma SPRo_snoc : forall fk sxo s, SPRo fk (sxo ++ [s]) = kw s :: FM fk s (SPRo fk sxo).
Proof.
  intros fk sxo s. induction sxo as [|x rest IH]; [destruct s; reflexivity|].
  cbn [SPRo app]. rewrite IH, chainRo_snoc, FM_app. reflexivity.
Qed.

Lemma carry_vertical : forall log kn,
  carry log kn [] = (SPRo (facts_of kn) (rev log) ++ chainRo (facts_of kn) (rev log) kn, [], []).
Proof.
  intros log kn. induction log as [|[a w v] older IH]; [reflexivity|].
  cbn [carry rev]. pose proof (carry_facts older kn []) as HF. rewrite IH in HF |- *. cbn [fst] in HF.
  cbv beta iota zeta. rewrite !facts_of_filter in *. rewrite HF.
  rewrite p_prunepc_eq by constructor. rewrite prunep_nil.
  match goal with |- context [flat_map ?g ?l] => change (flat_map g l) with (FM (List.filter is_factb kn) (SE a w v) l) end.
  rewrite FM_app, SPRo_snoc, chainRo_snoc. reflexivity.
Qed.

Definition strip (sx : stx) : sentry := SE (sx_a sx) (sx_w sx) (sx_v sx).
Definition SX_OK (bc : bctx) (t : ntab) (sx : stx) : Prop :=
  In (a_base (sx_a sx), sx_bid sx) (nt_bucket t (bkey (a_base (sx_a sx))))
  /\ sx_br sx = base_rangeB bc (a_base (sx_a sx))
  /\ sx_sp sx = mk_sprepB bc (a_base (sx_a sx)) (a_off (sx_a sx)) (elen (sx_w sx)).

Lemma g1cB_eq : forall fk sx,
  sx_sp sx = mk_sprepB (mkbc fk) (a_base (sx_a sx)) (a_off (sx_a sx)) (elen (sx_w sx)) ->
  flat_map (g1cB (mkbc fk) sx) = FM fk (strip sx).
Proof.
  intros fk sx Hsp. apply functional_extensionality; intros l. unfold FM, strip. f_equal.
  apply functional_extensionality; intros K. unfold g1cB, obrB. rewrite Hsp. autorewrite with bceq.
  rewrite p_prune1pc_eq by (destruct (kbase K); reflexivity). rewrite prune1p_nil. reflexivity.
Qed.
Lemma chain_slow_eq : forall fk sxs l,
  Forall (fun sx => sx_sp sx = mk_sprepB (mkbc fk) (a_base (sx_a sx)) (a_off (sx_a sx)) (elen (sx_w sx))) sxs ->
  chain_slow (mkbc fk) sxs l = chainRo fk (map strip sxs) l.
Proof.
  intros fk sxs. induction sxs as [|sx rest IH]; intros l HF; [reflexivity|].
  apply Forall_cons_iff in HF as [H1 HF]. cbn [chain_slow chainRo map]. rewrite (g1cB_eq _ _ H1). apply IH. exact HF.
Qed.

Lemma flat_map_flat_map : forall (A B C : Type) (f : A -> list B) (g : B -> list C) l,
  flat_map g (flat_map f l) = flat_map (fun x => flat_map g (f x)) l.
Proof. intros. induction l as [|x r IH]; [reflexivity|]. cbn. rewrite flat_map_app', IH. reflexivity. Qed.
Lemma chain_slow_flat_map : forall bc sxs l, chain_slow bc sxs l = flat_map (fun K => chain_slow bc sxs [K]) l.
Proof.
  intros bc sxs. induction sxs as [|sx rest IH]; intros l.
  - cbn. induction l as [|x r IHl]; [reflexivity|]. cbn. rewrite <- IHl. reflexivity.
  - cbn [chain_slow]. rewrite IH. rewrite flat_map_flat_map.
    f_equal. apply functional_extensionality. intros K. cbn [flat_map]. rewrite app_nil_r. rewrite <- IH. reflexivity.
Qed.
Lemma chainK2_eq : forall fk sxs K okb same_of br2,
  Forall (fun sx => sx_sp sx = mk_sprepB (mkbc fk) (a_base (sx_a sx)) (a_off (sx_a sx)) (elen (sx_w sx))) sxs ->
  okb = kbase K ->
  match okb with
  | Some kb => br2 = base_rangeB (mkbc fk) kb /\ Forall (fun sx => same_of (sx_bid sx) = expr_eqb kb (a_base (sx_a sx))) sxs
  | None => br2 = None
  end ->
  chainK2 (mkbc fk) sxs K okb same_of br2 = chain_slow (mkbc fk) sxs [K].
Proof.
  intros fk sxs. induction sxs as [|sx rest IH]; intros K okb same_of br2 HS Hokb HK; [reflexivity|].
  apply Forall_cons_iff in HS as [H1 HS]. cbn [chainK2 chain_slow flat_map]. rewrite app_nil_r.
  unfold g1cB at 1.
  assert (E : pk_list K (prune1pcK (mkbc fk) (sx_sp sx) (sx_a sx) (sx_w sx) (sx_v sx) K (same_of (sx_bid sx)) br2)
              = fst (fst (prune1pcB (mkbc fk) (sx_sp sx) (sx_a sx) (sx_w sx) (sx_v sx) K [] (obrB (mkbc fk) K)))).
  { autorewrite with bceq. unfold obrB. rewrite <- Hokb. destruct okb as [kb|].
    - destruct HK as [-> HK]. apply Forall_cons_iff in HK as [HK1 HK]. apply prune1pcK_eq. rewrite <- Hokb. exact HK1.
    - subst br2. apply prune1pcK_eq. rewrite <- Hokb. exact I. }
  destruct (prune1pcK _ _ _ _ _ K _ br2) as [|l]; cbn [pk_list] in E; rewrite <- E.
  - apply IH; [exact HS|exact Hokb|]. destruct okb as [kb|]; [|exact HK].
    destruct HK as [Hbr HK]. apply Forall_cons_iff in HK as [_ HK]. exact (conj Hbr HK).
  - destruct okb as [kb|]; [|reflexivity]. rewrite (chain_slow_flat_map _ rest l).
    f_equal. apply functional_extensionality. intros K'.
    destruct (kbase K') as [kb'|] eqn:HB'; [|reflexivity].
    destruct (expr_eqb kb' kb) eqn:EQ; [|reflexivity].
    apply p_expr_eqb_eq in EQ. subst kb'.
    apply IH; [exact HS|symmetry; exact HB'|].
    destruct HK as [Hbr HK]. apply Forall_cons_iff in HK as [_ HK]. exact (conj Hbr HK).
Qed.

Lemma SX_OK_mono : forall bc t t' sx,
  (forall k p, In p (nt_bucket t k) -> In p (nt_bucket t' k)) -> SX_OK bc t sx -> SX_OK bc t' sx.
Proof. intros bc t t' sx Hm (H1 & H2 & H3). split; [apply Hm; exact H1|]. split; assumption. Qed.

Lemma mk_stxs_ok : forall fk log t sxs t',
  NTI (mkbc fk) t -> mk_stxs (mkbc fk) log t = (sxs, t') ->
  NTI (mkbc fk) t' /\ Forall (SX_OK (mkbc fk) t') sxs /\ map strip sxs = rev log
  /\ (forall k p, In p (nt_bucket t k) -> In p (nt_bucket t' k)).
Proof.
  intros fk log. induction log as [|[a w v] older IH]; intros t sxs t' HT H.
  - cbn in H. injection H as <- <-. split; [exact HT|]. split; [constructor|]. split; [reflexivity|]. intros; assumption.
  - cbn [mk_stxs] in H. destruct (mk_stxs (mkbc fk) older t) as [sxs0 t1] eqn:E0.
    destruct (intern (mkbc fk) t1 (a_base a)) as [[bid bi] t2] eqn:EI.
    injection H as <- <-.
    destruct (IH t sxs0 t1 HT E0) as (HT1 & HS & Hmap & Hm1).
    destruct (intern_ok _ _ _ _ _ _ HT1 EI) as (HT2 & -> & HIn & Hm2).
    split; [exact HT2|]. split.
    + apply Forall_app. split.
      * apply Forall_impl with (P := SX_OK (mkbc fk) t1); [|exact HS]. intros sx. apply SX_OK_mono. exact Hm2.
      * constructor; [|constructor]. split; [exact HIn|]. split; reflexivity.
    + split; [rewrite map_app, Hmap; reflexivity|]. intros k p Hp. apply Hm2. apply Hm1. exact Hp.
Qed.

Lemma Forall_SX_sp : forall fk t sxs, Forall (SX_OK (mkbc fk) t) sxs ->
  Forall (fun sx => sx_sp sx = mk_sprepB (mkbc fk) (a_base (sx_a sx)) (a_off (sx_a sx)) (elen (sx_w sx))) sxs.
Proof. intros fk t sxs H. apply Forall_impl with (P := SX_OK (mkbc fk) t); [|exact H]. intros sx (_ & _ & X). exact X. Qed.

Lemma Forall_SX_same : forall fk t sxs kb bid,
  NTI (mkbc fk) t -> In (kb, bid) (nt_bucket t (bkey kb)) -> Forall (SX_OK (mkbc fk) t) sxs ->
  Forall (fun sx => Pos.eqb bid (sx_bid sx) = expr_eqb kb (a_base (sx_a sx))) sxs.
Proof.
  intros fk t sxs kb bid HT HIn H. apply Forall_impl with (P := SX_OK (mkbc fk) t); [|exact H].
  intros sx (H1 & _ & _). exact (nt_same_eq _ _ _ _ _ _ HT HIn H1).
Qed.

Lemma stores_part_eq : forall fk t sxs,
  NTI (mkbc fk) t -> Forall (SX_OK (mkbc fk) t) sxs ->
  stores_part (mkbc fk) sxs = SPRo fk (map strip sxs).
Proof.
  intros fk t sxs HT. induction sxs as [|sx newer IH]; intros HS; [reflexivity|].
  apply Forall_cons_iff in HS as [H1 HS]. cbn [stores_part SPRo map]. rewrite (IH HS). f_equal.
  destruct H1 as (HIn & Hbr & _). destruct (sx_a sx) as [b o] eqn:Ea. cbn [a_base a_off] in HIn, Hbr.
  rewrite chainK2_eq; [unfold kw, strip; rewrite Ea; apply chain_slow_eq; exact (Forall_SX_sp _ _ _ HS) | exact (Forall_SX_sp _ _ _ HS) | reflexivity |].
  cbn [a_base]. split; [exact Hbr|]. exact (Forall_SX_same _ _ _ _ _ HT HIn HS).
Qed.

Fixpoint pt_map {A B : Type} (f : A -> B) (t : ptree A) : ptree B :=
  match t with
  | PTLeaf => PTLeaf
  | PTNode l o r => PTNode (pt_map f l) (match o with Some a => Some (f a) | None => None end) (pt_map f r)
  end.
Lemma pt_get_map : forall (A B : Type) (f : A -> B) t k,
  pt_get (pt_map f t) k = match pt_get t k with Some a => Some (f a) | None => None end.
Proof. intros A B f t. induction t as [|l IHl o r IHr]; intros k; [destruct k; reflexivity|]. destruct k; cbn; auto. Qed.

Definition kdescr (K : kentry) : option (expr * Z * option Z) :=
  match K with
  | KWord (SA kb kk) w _ => Some (kb, kk, Some (zlit64 (Z.of_nat w)))
  | KZero (SA kb kk) len | KUnk (SA kb kk) len | KFill (SA kb kk) len _ | KBlob (SA kb kk) len _ =>
      Some (kb, kk, match len with ELit z => Some (zlit64 z) | _ => None end)
  | KImg lo hi => Some (ELit 0%Z, lo, if Z.ltb (hi - lo) (2 ^ 64) then Some (zlit64 (hi - lo)) else None)
  | _ => None
  end.
Record einfo := EI { ei_bid : positive; ei_gid : positive; ei_kb : expr; ei_br : option (Z * Z); ei_k : Z; ei_m : option Z }.

Definition gval : Type := (positive * option (Z * Z) * (Z * Z))%type.
Definition gtab := ptree gval.
Record gst := GST { gs_gid : ptree (ptree positive); gs_next : positive; gs_bnds : gtab }.
Definition gst_empty : gst := GST PTLeaf xH PTLeaf.
Definition gkey (kk : Z) : positive :=
  let g := Z.shiftr kk 16 in Z.to_pos (if Z.leb 0 g then 2 * g + 1 else - (2 * g))%Z.
Definition ggroup (gs : gst) (bid : positive) (kk : Z) : positive * gst :=
  let gk := gkey kk in
  let inner := match pt_get (gs_gid gs) bid with Some i => i | None => PTLeaf end in
  match pt_get inner gk with
  | Some gid => (gid, gs)
  | None => let gid := gs_next gs in
            (gid, GST (pt_set bid (pt_set gk gid inner) (gs_gid gs)) (Pos.succ gid) (gs_bnds gs))
  end.
Definition bnd_add (gs : gst) (gid bid : positive) (obr : option (Z * Z)) (lo hi : Z) : gst :=
  GST (gs_gid gs) (gs_next gs)
      (match pt_get (gs_bnds gs) gid with
       | Some (b, o, (l, h)) => pt_set gid (b, o, (Z.min l lo, Z.max h hi)) (gs_bnds gs)
       | None => pt_set gid (bid, obr, (lo, hi)) (gs_bnds gs)
       end).
Fixpoint scan_entries (bc : bctx) (kn : list kentry) (t : ntab) (gs : gst) : list (option einfo) * ntab * gst :=
  match kn with
  | [] => ([], t, gs)
  | K :: rest =>
      match kdescr K with
      | Some (kb, kk, om) =>
          let '(r, t1) := intern bc t kb in
          let '(bid, bi) := r in
          let '(gid, gs1) := match om with
                             | Some m => let '(gid, gs0) := ggroup gs bid kk in (gid, bnd_add gs0 gid bid (bi_br bi) kk (kk + m)%Z)
                             | None => (xH, gs)
                             end in
          let '(infos, t2, gs2) := scan_entries bc rest t1 gs1 in
          (Some (EI bid gid kb (bi_br bi) kk om) :: infos, t2, gs2)
      | None =>
          let '(infos, t2, gs2) := scan_entries bc rest t gs in
          (None :: infos, t2, gs2)
      end
  end.

Definition sx_m1 (sx : stx) : Z := zlit64 (Z.of_nat (sx_w sx)).

Definition verdict (sx : stx) (g : gval) : bool :=
  match g with
  | (b, obr, (glo, ghi)) =>
      if Pos.eqb b (sx_bid sx) then false else
      match sp_rng (sx_sp sx), obr with
      | Some (lo1, hi1), Some (lo2, hi2) =>
          (Z.leb (hi1 + a_off (sx_a sx) + sx_m1 sx - lo2) glo || Z.leb ghi (lo1 + a_off (sx_a sx) - hi2))%bool
      | _, _ => false
      end
  end.

Fixpoint mk_fl (g : gval) (sxs : list stx) : list (stx * list stx) :=
  match sxs with
  | [] => []
  | sx :: rest => if verdict sx g then mk_fl g rest else (sx, rest) :: mk_fl g rest
  end.
Definition gfl : Type := (gval * list (stx * list stx))%type.
Definition mk_gl (bnds : gtab) (sxs : list stx) : ptree gfl := pt_map (fun g => (g, mk_fl g sxs)) bnds.

Definition obr_eqb (a b : option (Z * Z)) : bool :=
  match a, b with
  | Some (x1, y1), Some (x2, y2) => Z.eqb x1 x2 && Z.eqb y1 y2
  | None, None => true
  | _, _ => false
  end%bool.

Definition inb (g : gval) (ei : einfo) : bool :=
  match ei_m ei, g with
  | Some m, (b, obr, (lo, hi)) =>
      Pos.eqb b (ei_bid ei) && obr_eqb obr (ei_br ei) && Z.leb lo (ei_k ei) && Z.leb (ei_k ei + m) hi
  | _, _ => false
  end%bool.

Fixpoint chainKF (bc : bctx) (fl : list (stx * list stx)) (K : kentry) (okb : option expr) (same_of : positive -> bool)
         (br2 : option (Z * Z)) : list kentry :=
  match fl with
  | [] => [K]
  | (sx, rest) :: fl' =>
      match prune1pcK bc (sx_sp sx) (sx_a sx) (sx_w sx) (sx_v sx) K (same_of (sx_bid sx)) br2 with
      | PKeep => chainKF bc fl' K okb same_of br2
      | PRepl l =>
          match okb with
          | Some kb =>
              flat_map (fun K' => match kbase K' with
                                  | Some kb' => if expr_eqb kb' kb then chainK2 bc rest K' okb same_of br2 else chain_slow bc rest [K']
                                  | None => chain_slow bc rest [K']
                                  end) l
          | None => chain_slow bc rest l
          end
      end
  end.

Fixpoint entriesG (bc : bctx) (sxs : list stx) (gl : ptree gfl) (kn : list kentry) (infos : list (option einfo)) : list kentry :=
  match kn, infos with
  | K :: rest, oi :: irest =>
      (match oi with
       | Some ei =>
           let okb := kbase K in
           let same_of := match okb with Some _ => Pos.eqb (ei_bid ei) | None => fun _ => false end in
           let br2 := match okb with Some _ => ei_br ei | None => None end in
           match pt_get gl (ei_gid ei) with
           | Some (g, fl) => if inb g ei then chainKF bc fl K okb same_of br2 else chainK2 bc sxs K okb same_of br2
           | None => chainK2 bc sxs K okb same_of br2
           end
       | None => chainK2 bc sxs K None (fun _ => false) None
       end) ++ entriesG bc sxs gl rest irest
  | _, _ => []
  end.

Definition carryG (bc : bctx) (log : list sentry) (kn : list kentry) : list kentry :=
  let '(sxs, t0) := mk_stxs bc log nt_empty in
  let '(r, gs) := scan_entries bc kn t0 gst_empty in
  let '(infos, _) := r in
  stores_part bc sxs ++ entriesG bc sxs (mk_gl (gs_bnds gs) sxs) kn infos.

Lemma zlit64_idem : forall z, zlit64 (zlit64 z) = zlit64 z.
Proof.
  intros z. unfold zlit64. destruct (Z.leb 0 z && Z.ltb z two64)%bool eqn:E; [rewrite E; reflexivity|].
  pose proof (Z.mod_pos_bound z two64 ltac:(unfold two64; lia)) as B.
  replace (Z.leb 0 (z mod two64) && Z.ltb (z mod two64) two64)%bool with true; [reflexivity|].
  symmetry. apply andb_true_intro. split; [apply Z.leb_le|apply Z.ltb_lt]; lia.
Qed.

Lemma kdescr_kbase : forall K kb kk om,
  kdescr K = Some (kb, kk, om) -> kbase K = Some kb \/ (exists lo hi, K = KImg lo hi /\ kb = ELit 0%Z /\ kk = lo).
Proof.
  intros K kb kk om H.
  destruct K as [[b k] w' v|[b k] len|[b k] len bk|lo hi|e' m'|e' lo' hi'|[b k] n|a1 n1 a2 n2|[b k] len fc|[b k] len];
    cbn [kdescr kbase] in *; try discriminate; try (injection H as <- <- Hm); try (left; reflexivity).
  right. exists lo, hi. repeat split; congruence.
Qed.
Lemma kdescr_None_kbase : forall K, kdescr K = None -> kbase K = None.
Proof.
  intros K H. destruct K as [[b k] w' v|[b k] len|[b k] len bk|lo hi|e' m'|e' lo' hi'|[b k] n|a1 n1 a2 n2|[b k] len fc|[b k] len];
    cbn [kdescr kbase] in *; try discriminate; reflexivity.
Qed.

Lemma prune1pcK_keep_based : forall bc sp wa w wv K kb kk m lo1 hi1 lo2 hi2,
  kbase K = Some kb -> kdescr K = Some (kb, kk, Some m) ->
  sp_rng sp = Some (lo1, hi1) -> base_rangeB bc kb = Some (lo2, hi2) ->
  (hi1 + a_off wa + zlit64 (Z.of_nat w) <= lo2 + kk \/ hi2 + kk + m <= lo1 + a_off wa)%Z ->
  prune1pcK bc sp wa w wv K false (base_rangeB bc kb) = PKeep.
Proof.
  intros bc sp wa w wv K kb kk m lo1 hi1 lo2 hi2 HB HD Hsp Hbr Hnum.
  destruct K as [[b k] w' v|[b k] len|[b k] len bk|lo hi|e' m'|e' lo' hi'|[b k] n|a1 n1 a2 n2|[b k] len fc|[b k] len];
    cbn [kbase kdescr] in HB, HD; try discriminate; injection HB as ->;
    try (injection HD as <- <-); try (destruct len as [z| | | | | | |]; try discriminate; injection HD as <- <-);
    unfold prune1pcK; cbn [a_base a_off]; unfold ranges_apart_pcB; cbn [elen]; rewrite Hsp, Hbr;
    match goal with |- context [if ((?a <=? ?b) || (?c <=? ?d))%Z then _ else _] =>
      replace ((a <=? b) || (c <=? d))%Z%bool with true; [reflexivity|];
      symmetry; apply Bool.orb_true_iff; destruct Hnum as [H|H]; [left|right]; apply Z.leb_le; rewrite ?zlit64_idem; lia end.
Qed.

Lemma prune1pcK_keep_img : forall bc sp wa w wv lo hi m lo1 hi1 lo2 hi2 same br2,
  kdescr (KImg lo hi) = Some (ELit 0%Z, lo, Some m) ->
  expr_eqb (ELit 0%Z) (a_base wa) = false ->
  sp_rng sp = Some (lo1, hi1) -> base_rangeB bc (ELit 0%Z) = Some (lo2, hi2) ->
  (hi1 + a_off wa + zlit64 (Z.of_nat w) <= lo2 + lo \/ hi2 + lo + m <= lo1 + a_off wa)%Z ->
  prune1pcK bc sp wa w wv (KImg lo hi) same br2 = PKeep.
Proof.
  intros bc sp wa w wv lo hi m lo1 hi1 lo2 hi2 same br2 HD Hne Hsp Hbr Hnum.
  cbn [kdescr] in HD. destruct (Z.ltb (hi - lo) (2 ^ 64)) eqn:Hlt; [|discriminate]. injection HD as <-.
  unfold prune1pcK. destruct wa as [wb k]. cbn [a_base a_off] in *.
  assert (STEP : (if ranges_apart_pB bc sp wb k (elen w) (ELit 0%Z) lo (ELit (hi - lo)) then PKeep else PRepl []) = PKeep).
  { unfold ranges_apart_pB. cbn [elen]. rewrite Hsp, Hbr.
    match goal with |- context [if ((?a <=? ?b) || (?c <=? ?d))%Z then _ else _] =>
      replace ((a <=? b) || (c <=? d))%Z%bool with true; [reflexivity|];
      symmetry; apply Bool.orb_true_iff; destruct Hnum as [H|H]; [left|right]; apply Z.leb_le; rewrite ?zlit64_idem; lia end. }
  rewrite Hlt. destruct wb as [z| | | | | | |]; try exact STEP.
  destruct z; try exact STEP. cbn in Hne. discriminate.
Qed.

Definition EINF (bc : bctx) (t : ntab) (K : kentry) (oi : option einfo) : Prop :=
  match oi with
  | None => kdescr K = None
  | Some ei => kdescr K = Some (ei_kb ei, ei_k ei, ei_m ei)
               /\ In (ei_kb ei, ei_bid ei) (nt_bucket t (bkey (ei_kb ei)))
               /\ ei_br ei = base_rangeB bc (ei_kb ei)
  end.

Lemma scan_entries_ok : forall fk kn t gs infos t' gs',
  NTI (mkbc fk) t -> scan_entries (mkbc fk) kn t gs = (infos, t', gs') ->
  NTI (mkbc fk) t'
  /\ (forall k p, In p (nt_bucket t k) -> In p (nt_bucket t' k))
  /\ Forall2 (EINF (mkbc fk) t') kn infos.
Proof.
  intros fk kn. induction kn as [|K rest IH]; intros t gs infos t' gs' HT H.
  - cbn in H. injection H as <- <- <-. split; [exact HT|]. split; [intros; assumption|]. constructor.
  - cbn [scan_entries] in H.
    destruct (kdescr K) as [[[kb kk] om]|] eqn:HD.
    + destruct (intern (mkbc fk) t kb) as [[bid bi] t1] eqn:EI.
      destruct (intern_ok _ _ _ _ _ _ HT EI) as (HT1 & Hbi & HIn & Hm1).
      lazymatch type of H with (let '(_, _) := ?X in _) = _ => destruct X as [gid gs1] end.
      destruct (scan_entries (mkbc fk) rest t1 _) as [[infos2 t2] gs2] eqn:ES.
      injection H as <- <- <-.
      destruct (IH _ _ _ _ _ HT1 ES) as (HT2 & Hm2 & HF).
      split; [exact HT2|]. split; [intros k p Hp; apply Hm2; apply Hm1; exact Hp|].
      constructor; [|exact HF]. cbn [EINF ei_kb ei_k ei_m ei_bid ei_br].
      split; [exact HD|]. split; [apply Hm2; exact HIn|]. rewrite Hbi. reflexivity.
    + destruct (scan_entries (mkbc fk) rest t gs) as [[infos2 t2] gs2] eqn:ES.
      injection H as <- <- <-.
      destruct (IH _ _ _ _ _ HT ES) as (HT2 & Hm2 & HF).
      split; [exact HT2|]. split; [exact Hm2|]. constructor; [exact HD | exact HF].
Qed.

Lemma chainKF_eq : forall bc g sxs K okb same_of br2,
  (forall sx, In sx sxs -> verdict sx g = true ->
     prune1pcK bc (sx_sp sx) (sx_a sx) (sx_w sx) (sx_v sx) K (same_of (sx_bid sx)) br2 = PKeep) ->
  chainKF bc (mk_fl g sxs) K okb same_of br2 = chainK2 bc sxs K okb same_of br2.
Proof.
  intros bc g sxs. induction sxs as [|sx rest IH]; intros K okb same_of br2 Hf; [reflexivity|].
  cbn [mk_fl chainK2].
  assert (IH' : chainKF bc (mk_fl g rest) K okb same_of br2 = chainK2 bc rest K okb same_of br2)
    by (apply IH; intros; apply Hf; [right|]; assumption).
  destruct (verdict sx g) eqn:Hv.
  - rewrite (Hf sx (or_introl eq_refl) Hv). exact IH'.
  - cbn [chainKF]. destruct (prune1pcK _ _ _ _ _ K _ br2); [exact IH'|reflexivity].
Qed.

Lemma verdict_inb_num : forall sx g ei m,
  verdict sx g = true -> inb g ei = true -> ei_m ei = Some m ->
  Pos.eqb (ei_bid ei) (sx_bid sx) = false
  /\ exists lo1 hi1 lo2 hi2, sp_rng (sx_sp sx) = Some (lo1, hi1) /\ ei_br ei = Some (lo2, hi2)
     /\ (hi1 + a_off (sx_a sx) + zlit64 (Z.of_nat (sx_w sx)) <= lo2 + ei_k ei \/ hi2 + ei_k ei + m <= lo1 + a_off (sx_a sx))%Z.
Proof.
  intros sx [[b obr] [glo ghi]] ei m Hv Hi Hm. unfold verdict in Hv. unfold inb in Hi. rewrite Hm in Hi.
  apply andb_prop in Hi as [Hi H4]. apply andb_prop in Hi as [Hi H3]. apply andb_prop in Hi as [H1 H2].
  apply Pos.eqb_eq in H1. subst b. apply Z.leb_le in H3. apply Z.leb_le in H4.
  destruct (Pos.eqb (ei_bid ei) (sx_bid sx)); [discriminate|]. split; [reflexivity|].
  destruct (sp_rng (sx_sp sx)) as [[lo1 hi1]|]; [|discriminate].
  destruct obr as [[lo2 hi2]|]; [|discriminate].
  destruct (ei_br ei) as [[x2 y2]|]; [|discriminate]. cbn [obr_eqb] in H2. apply andb_prop in H2 as [X Y].
  apply Z.eqb_eq in X. apply Z.eqb_eq in Y. subst x2 y2.
  exists lo1, hi1, lo2, hi2. split; [reflexivity|]. split; [reflexivity|].
  unfold sx_m1 in Hv. apply Bool.orb_prop in Hv. destruct Hv as [H|H]; apply Z.leb_le in H; lia.
Qed.

Lemma entriesG_eq : forall fk sxs bnds kn infos t1,
  NTI (mkbc fk) t1 -> Forall (SX_OK (mkbc fk) t1) sxs -> Forall2 (EINF (mkbc fk) t1) kn infos ->
  entriesG (mkbc fk) sxs (mk_gl bnds sxs) kn infos = chainRo fk (map strip sxs) kn.
Proof.
  intros fk sxs bnds kn infos t1 HT HS HF. induction HF as [|K oi rest irest HK HF IH].
  - cbn. clear. induction sxs as [|sx r IH]; [reflexivity|]. cbn. destruct (strip sx). exact IH.
  - cbn [entriesG]. change (K :: rest) with ([K] ++ rest). rewrite chainRo_app, IH. f_equal.
    rewrite <- (chain_slow_eq fk sxs [K] (Forall_SX_sp _ _ _ HS)).
    pose proof (Forall_SX_sp _ _ _ HS) as HSP.
    destruct oi as [ei|]; cbn [EINF] in HK.
    + destruct HK as (HD & HIn & Hbr).

      assert (FULL : forall okb, okb = kbase K ->
        chainK2 (mkbc fk) sxs K okb
          (match okb with Some _ => Pos.eqb (ei_bid ei) | None => fun _ => false end)
          (match okb with Some _ => ei_br ei | None => None end) = chain_slow (mkbc fk) sxs [K]).
      { intros okb Hokb. apply chainK2_eq; [exact HSP|exact Hokb|].
        destruct okb as [kb|]; [|reflexivity].
        destruct (kdescr_kbase _ _ _ _ HD) as [HB|(lo & hi & -> & _ & _)]; [|cbn in Hokb; discriminate].
        rewrite <- Hokb in HB. injection HB as ->.
        split; [exact Hbr|]. exact (Forall_SX_same _ _ _ _ _ HT HIn HS). }
      unfold mk_gl. rewrite pt_get_map.
      destruct (pt_get bnds (ei_gid ei)) as [g|]; [|apply FULL; reflexivity].
      destruct (inb g ei) eqn:Hinb; [|apply FULL; reflexivity].
      rewrite <- (FULL (kbase K) eq_refl). apply chainKF_eq.
      intros sx Hsx Hv.
      assert (Hm : exists m, ei_m ei = Some m).
      { unfold inb in Hinb. destruct (ei_m ei) as [m|]; [exists m; reflexivity|discriminate]. }
      destruct Hm as [m Hm].
      destruct (verdict_inb_num _ _ _ _ Hv Hinb Hm) as (Hne & lo1 & hi1 & lo2 & hi2 & Hsp & Hbr2 & Hnum).
      pose proof (proj1 (Forall_forall _ _) HS sx Hsx) as (SXin & SXbr & SXsp).
      rewrite Hm in HD.
      destruct (kdescr_kbase _ _ _ _ HD) as [HB|(lo & hi & -> & Hkb & Hk)].
      * rewrite HB. rewrite Hne. rewrite Hbr. eapply prune1pcK_keep_based; [exact HB|exact HD|exact Hsp| | exact Hnum].
        rewrite <- Hbr. exact Hbr2.
      * cbn [kbase]. rewrite Hkb, Hk in *.
        eapply prune1pcK_keep_img; [exact HD| |exact Hsp| rewrite <- Hbr; exact Hbr2 | exact Hnum].
        rewrite <- (nt_same_eq _ _ _ _ _ _ HT HIn SXin). exact Hne.
    + apply chainK2_eq; [exact HSP| symmetry; apply kdescr_None_kbase; exact HK | reflexivity].
Qed.

Lemma carryG_eq : forall log kn,
  carryG (mkbc (facts_of kn)) log kn = SPRo (facts_of kn) (rev log) ++ chainRo (facts_of kn) (rev log) kn.
Proof.
  intros log kn. unfold carryG.
  destruct (mk_stxs (mkbc (facts_of kn)) log nt_empty) as [sxs t0] eqn:E.
  destruct (mk_stxs_ok _ _ _ _ _ (NTI_empty _) E) as (HT0 & HS0 & Hmap & _).
  destruct (scan_entries (mkbc (facts_of kn)) kn t0 gst_empty) as [[infos t1] gs] eqn:ES.
  destruct (scan_entries_ok _ _ _ _ _ _ _ HT0 ES) as (HT1 & Hm & HF).
  assert (HS1 : Forall (SX_OK (mkbc (facts_of kn)) t1) sxs).
  { apply Forall_impl with (P := SX_OK (mkbc (facts_of kn)) t0); [|exact HS0]. intros sx. apply SX_OK_mono. exact Hm. }
  rewrite (stores_part_eq _ _ _ HT0 HS0), (entriesG_eq _ _ _ _ _ _ HT1 HS1 HF), Hmap. reflexivity.
Qed.

Definition carryK (bc : bctx) (log : list sentry) (kn : list kentry) (hints : list bool)
  : list kentry * list sidecond * list bool :=
  match log, hints with
  | [], _ => (kn, [], hints)
  | _, [] => (carryG bc log kn, [], [])
  | _, _ => carryB bc log kn hints
  end.
Lemma carryK_eq : forall log kn hints,
  carryK (mkbc (facts_of kn)) log kn hints = carry log kn hints.
Proof.
  intros log kn hints. unfold carryK. destruct log as [|s older]; [reflexivity|].
  destruct hints as [|h hs]; [|apply carryB_eq].
  rewrite carry_vertical, carryG_eq. reflexivity.
Qed.

End AX2B.

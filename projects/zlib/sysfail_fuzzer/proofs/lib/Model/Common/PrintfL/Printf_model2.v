(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate Printf_model2 to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Common/Printf_model.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool String Ascii.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

 
 
 
 
Definition oct_digits (x : Z) : list Z := digits_aux 22 8 (fun v => 48 + v) x [].

 
 
 
 
Definition conv_type2 (t : Z) : option Z :=
  if t =? 99 then Some T_INT                                                
  else if t =? 111 then Some T_UINT                                         
  else conv_type t.
Definition conv_type_l2 (t : Z) : option Z :=
  if t =? 111 then Some T_ULONG else conv_type_l t.                         
Definition conv_type_ll2 (t : Z) : option Z :=
  if t =? 111 then Some T_ULLONG else conv_type_ll t.                       
Definition conv_state2 (s : list Z) : option (Z * Z * nat) :=
  match s with
  | [] => None
  | t :: s' =>
      if t =? 108 then
        match s' with
        | [] => None
        | t2 :: s'' =>
            if t2 =? 108 then
              match s'' with
              | [] => None
              | t3 :: _ => let? ty := conv_type_ll2 t3 in Some (ty, LLPRE, 3%nat)
              end
            else let? ty := conv_type_l2 t2 in Some (ty, LPRE, 2%nat)
        end
      else let? ty := conv_type2 t in Some (ty, BARE, 1%nat)
  end.



Definition parse_dir_new (s : list Z) : option (dir * bool * list Z) :=
  let positional := match s with
                    | c1 :: c2 :: _ => is_digit c1 && (c2 =? 36)
                    | [c1] => is_digit c1
                    | [] => false
                    end in
  if positional then None else
  let '(fl, s1) := parse_flags s 0 in
  match s1 with
  | [] => None
  | c1 :: _ =>
    if c1 =? 42 then None else                                              
    let? (w, s2) := getint s1 0 in
    match s2 with
    | [] => None
    | c2 :: s2' =>
      let pxs : option (Z * bool * bool * list Z) :=
        if c2 =? 46 then                                                    
          match s2' with
          | [] => None
          | c3 :: s3' =>
              if c3 =? 42 then                                              
                match s3' with
                | c4 :: c5 :: _ => if is_digit c4 && (c5 =? 36) then None   
                                   else Some (0, true, true, s3')
                | _ => Some (0, true, true, s3')
                end
              else let? (p, s3) := getint s2' 0 in Some (p, true, false, s3)
          end
        else Some (-1, false, false, s2) in
      match pxs with
      | None => None
      | Some (p, xp, star, s3) =>
        let? (ty, ps, n) := conv_state2 s3 in
        Some (mkDir fl w p xp (nth (n - 1) s3 0) ty, star, skipn n s3)
      end
    end
  end.

 
Definition parse_dir2 (s : list Z) : option (dir * bool * list Z) :=
  match parse_dir s with
  | Some (d, s3) => Some (d, false, s3)
  | None => parse_dir_new s
  end.

 
 
 
Definition conv_pieces2 (cnt : Z) (d : dir) (a : parg) : option (list (list Z) * Z) :=
  let fl := if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD) in
  let w := d_w d in let p := d_p d in let xp := d_xp d in let t := d_t d in
  if t =? 99 then                                                           
    match a with
    | PA_i i =>
        if negb (d_ty d =? T_INT) then None else
         
        tail_pieces cnt (Z.land fl (Z.lnot ZERO_PAD)) w 1 [] [i mod 256]
    | _ => None
    end
  else if t =? 111 then                                                     
    let oct (u : Z) :=
      let body := oct_digits u in
       
      let p := if negb (Z.land fl ALT_FORM =? 0) && (p <? zlength body + 1) then zlength body + 1 else p in
      int_pieces cnt fl w p xp u [] body in
    match a with
    | PA_u u => if negb (d_ty d =? T_UINT) then None else oct u
    | PA_lu u => if negb ((d_ty d =? T_ULONG) || (d_ty d =? T_ULLONG)) then None else oct u
    | _ => None
    end
  else conv_pieces cnt d a.

 
Definition star_dir (d : dir) (p : Z) : dir := mkDir (d_fl d) (d_w d) p (0 <=? p) (d_t d) (d_ty d).

Fixpoint printf_pieces_loop2 (fuel : nat) (s : list Z) (args : list parg) (cnt : Z) {struct fuel}
    : option (list (list Z) * Z) :=
  match fuel with
  | O => None
  | S fuel' =>
    match s with
    | [] => None
    | c :: _ =>
      if c =? 0 then Some ([], cnt) else
      let lit := lit_run s in
      let l := zlength lit in
      let s1 := skipn (Datatypes.length lit) s in
      match s1 with
      | [] => None
      | c1 :: s2 =>
        if (c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end then None
        else if 0 <? l then
          (if INT_MAX - cnt <? l then None
           else let? (ps, r) := printf_pieces_loop2 fuel' s1 args (cnt + l) in Some (lit :: ps, r))
        else
          match parse_dir s2 with
          | Some (d, s3) =>                           
              match args with
              | a :: args' =>
                  let? (ps1, cnt') := conv_pieces cnt d a in
                  let? (ps, r) := printf_pieces_loop2 fuel' s3 args' cnt' in
                  Some ([] :: ps1 ++ ps, r)
              | [] => None
              end
          | None =>                                   
              match parse_dir_new s2 with
              | Some (d, false, s3) =>
                  match args with
                  | a :: args' =>
                      let? (ps1, cnt') := conv_pieces2 cnt d a in
                      let? (ps, r) := printf_pieces_loop2 fuel' s3 args' cnt' in
                      Some ([] :: ps1 ++ ps, r)
                  | [] => None
                  end
              | Some (d, true, s3) =>
                  match args with
                  | PA_i pv :: a :: args' =>
                      let? (ps1, cnt') := conv_pieces2 cnt (star_dir d pv) a in
                      let? (ps, r) := printf_pieces_loop2 fuel' s3 args' cnt' in
                      Some ([] :: ps1 ++ ps, r)
                  | _ => None
                  end
              | None => None
              end
          end
      end
    end
  end.

Definition printf_pieces2 (fmt : list Z) (args : list parg) : option (list (list Z) * Z) :=
  printf_pieces_loop2 (Datatypes.length fmt) fmt args 0.

 
Definition pass1_ok2 (fmt : list Z) : bool :=
  let lit := lit_run fmt in
  (zlength lit <=? INT_MAX) &&
  match skipn (Datatypes.length lit) fmt with
  | [] => false
  | c1 :: s2 =>
      if c1 =? 0 then true
      else match s2 with
           | [] => false
           | c2 :: _ => negb (c2 =? 37) && match parse_dir2 s2 with Some _ => true | None => false end
           end
  end.

 
 
 
Local Ltac rd H := cbn [printf_pieces_loop printf_pieces_loop2] in H |- *.

 
Lemma printf_pieces_loop2_ext : forall fuel s args cnt x,
  printf_pieces_loop fuel s args cnt = Some x -> printf_pieces_loop2 fuel s args cnt = Some x.
Proof.
  induction fuel as [|fuel IH]; intros s args cnt x H; [discriminate H|].
  destruct s as [|c s0]; [discriminate H|].
  rd H.
  destruct (c =? 0); [exact H|].
  destruct (skipn (Datatypes.length (lit_run (c :: s0))) (c :: s0)) as [|c1 s2]; [discriminate H|].
  rd H.
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate H|].
  rd H.
  destruct (0 <? zlength (lit_run (c :: s0))); rd H.
  - destruct (INT_MAX - cnt <? zlength (lit_run (c :: s0))); [discriminate H|]. rd H.
    destruct (printf_pieces_loop fuel (c1 :: s2) args (cnt + zlength (lit_run (c :: s0)))) as [[ps r]|] eqn:L;
      [|discriminate H].
    rewrite (IH _ _ _ _ L). exact H.
  - destruct (parse_dir s2) as [[d s3]|] eqn:P; [|discriminate H]. rd H.
    destruct args as [|a args']; [discriminate H|]. rd H.
    destruct (conv_pieces cnt d a) as [[ps1 cnt']|]; [|discriminate H]. rd H.
    destruct (printf_pieces_loop fuel s3 args' cnt') as [[ps r]|] eqn:L; [|discriminate H].
    rewrite (IH _ _ _ _ L). exact H.
Qed.

Lemma printf_pieces2_ext : forall fmt args x, printf_pieces fmt args = Some x -> printf_pieces2 fmt args = Some x.
Proof. intros fmt args x H. exact (printf_pieces_loop2_ext _ _ _ _ _ H). Qed.

Lemma pass1_ok2_ext : forall fmt, pass1_ok fmt = true -> pass1_ok2 fmt = true.
Proof.
  intros fmt H. unfold pass1_ok, pass1_ok2 in *. cbv zeta in *.
  destruct (zlength (lit_run fmt) <=? INT_MAX); [|exact H]. cbn [andb] in H |- *.
  destruct (skipn (Datatypes.length (lit_run fmt)) fmt) as [|c1 s2]; [exact H|].
  destruct (c1 =? 0); [exact H|].
  destruct s2 as [|c2 s2']; [exact H|].
  destruct (negb (c2 =? 37)); [|exact H]. cbn [andb] in H |- *.
  unfold parse_dir2. destruct (parse_dir (c2 :: s2')) as [[d s3]|]; [reflexivity | discriminate H].
Qed.

 
 
 
Local Definition zs (s : string) : list Z := map (fun c => Z.of_nat (nat_of_ascii c)) (list_ascii_of_string s).
Local Definition out_of (r : option (list (list Z) * Z)) : option (list Z * Z) :=
  match r with Some (ps, n) => Some (List.concat ps, n) | None => None end.
Example pf2_c : out_of (printf_pieces2 (zs "%c" ++ [0]) [PA_i 65]) = Some (zs "A", 1).
Proof. vm_compute. reflexivity. Qed.
Example pf2_o : out_of (printf_pieces2 (zs "%o" ++ [0]) [PA_u 8]) = Some (zs "10", 2).
Proof. vm_compute. reflexivity. Qed.
Example pf2_alt_o : out_of (printf_pieces2 (zs "%#o" ++ [0]) [PA_u 8]) = Some (zs "010", 3).
Proof. vm_compute. reflexivity. Qed.
Example pf2_o0 : out_of (printf_pieces2 (zs "%o" ++ [0]) [PA_u 0]) = Some (zs "0", 1).
Proof. vm_compute. reflexivity. Qed.
Example pf2_x_o : out_of (printf_pieces2 (zs "%08x:%o" ++ [0]) [PA_u 255; PA_u 255]) = Some (zs "000000ff:377", 12).
Proof. vm_compute. reflexivity. Qed.
Example pf2_star_s : out_of (printf_pieces2 (zs "%.*s" ++ [0]) [PA_i 3; PA_s (zs "AAAAA")]) = Some (zs "AAA", 3).
Proof. vm_compute. reflexivity. Qed.
Example pf2_star_neg : out_of (printf_pieces2 (zs "%.*s" ++ [0]) [PA_i (-1); PA_s (zs "AB")]) = Some (zs "AB", 2).
Proof. vm_compute. reflexivity. Qed.
Example pf2_ld : out_of (printf_pieces2 (zs "%ld|%5d|%-5d" ++ [0]) [PA_li (-1); PA_i 7; PA_i 300])
                 = Some (zs "-1|    7|300  ", 14).
Proof. vm_compute. reflexivity. Qed.
Example pf2_pass1 : pass1_ok2 (zs "%.*s" ++ [0]) = true /\ pass1_ok2 (zs "%c" ++ [0]) = true
                    /\ pass1_ok (zs "%c" ++ [0]) = false.
Proof. vm_compute. repeat split. Qed.
